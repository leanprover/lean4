// Lean compiler output
// Module: Lean.Meta.Sym.Arith.Poly
// Imports: public import Init.Grind.Ring.CommSolver import Init.Data.Nat.Gcd import Init.Data.Nat.Lemmas import Init.Data.Nat.Internal.Linear import Init.WFTactics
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulMon(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulMonC(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_combine(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_combineC(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Mon_degree(lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConst(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_mulConstC(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_gcd(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_sharesVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_sharesVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_lcm(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_divides(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_divides___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_div(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_coprime(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_coprime___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Poly_spol_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_spol___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_spol___closed__0;
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_spol___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_spol___closed__1;
static lean_once_cell_t l_Lean_Grind_CommRing_Poly_spol___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_CommRing_Poly_spol___closed__2;
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_spol(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_degree___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_numTerms(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_numTerms___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_divides(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divides___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lc(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lc___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lm(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lm___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isZero(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isZero___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_getConst(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_getConst___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_checkCoeffs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_checkCoeffs___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_checkNoUnitMon(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_checkNoUnitMon___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_size___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_size___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_sharesVar(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
else
{
if (lean_obj_tag(v_x_2_) == 0)
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
lean_object* v_p_5_; lean_object* v_p_6_; lean_object* v_m_7_; lean_object* v_m_8_; lean_object* v_x_9_; lean_object* v_x_10_; uint8_t v___x_11_; 
v_p_5_ = lean_ctor_get(v_x_1_, 0);
v_p_6_ = lean_ctor_get(v_x_2_, 0);
v_m_7_ = lean_ctor_get(v_x_1_, 1);
v_m_8_ = lean_ctor_get(v_x_2_, 1);
v_x_9_ = lean_ctor_get(v_p_5_, 0);
v_x_10_ = lean_ctor_get(v_p_6_, 0);
v___x_11_ = lean_nat_dec_lt(v_x_9_, v_x_10_);
if (v___x_11_ == 0)
{
uint8_t v___x_12_; 
v___x_12_ = lean_nat_dec_eq(v_x_9_, v_x_10_);
if (v___x_12_ == 0)
{
v_x_2_ = v_m_8_;
goto _start;
}
else
{
return v___x_12_;
}
}
else
{
v_x_1_ = v_m_7_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_sharesVar___boxed(lean_object* v_x_15_, lean_object* v_x_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Lean_Grind_CommRing_Mon_sharesVar(v_x_15_, v_x_16_);
lean_dec(v_x_16_);
lean_dec(v_x_15_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_lcm(lean_object* v_x_19_, lean_object* v_x_20_){
_start:
{
if (lean_obj_tag(v_x_19_) == 0)
{
return v_x_20_;
}
else
{
if (lean_obj_tag(v_x_20_) == 0)
{
return v_x_19_;
}
else
{
lean_object* v_p_21_; lean_object* v_m_22_; lean_object* v_p_23_; lean_object* v_m_24_; lean_object* v_x_25_; lean_object* v_k_26_; lean_object* v___y_28_; lean_object* v_x_32_; lean_object* v_k_33_; uint8_t v___x_34_; 
v_p_21_ = lean_ctor_get(v_x_19_, 0);
v_m_22_ = lean_ctor_get(v_x_19_, 1);
v_p_23_ = lean_ctor_get(v_x_20_, 0);
v_m_24_ = lean_ctor_get(v_x_20_, 1);
v_x_25_ = lean_ctor_get(v_p_21_, 0);
v_k_26_ = lean_ctor_get(v_p_21_, 1);
v_x_32_ = lean_ctor_get(v_p_23_, 0);
v_k_33_ = lean_ctor_get(v_p_23_, 1);
v___x_34_ = lean_nat_dec_lt(v_x_25_, v_x_32_);
if (v___x_34_ == 0)
{
lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_44_; 
lean_inc(v_m_24_);
lean_inc_ref(v_p_23_);
v_isSharedCheck_44_ = !lean_is_exclusive(v_x_20_);
if (v_isSharedCheck_44_ == 0)
{
lean_object* v_unused_45_; lean_object* v_unused_46_; 
v_unused_45_ = lean_ctor_get(v_x_20_, 1);
lean_dec(v_unused_45_);
v_unused_46_ = lean_ctor_get(v_x_20_, 0);
lean_dec(v_unused_46_);
v___x_36_ = v_x_20_;
v_isShared_37_ = v_isSharedCheck_44_;
goto v_resetjp_35_;
}
else
{
lean_dec(v_x_20_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_44_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
uint8_t v___x_38_; 
v___x_38_ = lean_nat_dec_eq(v_x_25_, v_x_32_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; lean_object* v___x_41_; 
v___x_39_ = l_Lean_Grind_CommRing_Mon_lcm(v_x_19_, v_m_24_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 1, v___x_39_);
v___x_41_ = v___x_36_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v_p_23_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v___x_39_);
v___x_41_ = v_reuseFailAlloc_42_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
return v___x_41_;
}
}
else
{
uint8_t v___x_43_; 
lean_inc(v_k_33_);
lean_inc(v_k_26_);
lean_inc(v_x_25_);
lean_inc(v_m_22_);
lean_del_object(v___x_36_);
lean_dec_ref(v_p_23_);
lean_dec_ref_known(v_x_19_, 2);
v___x_43_ = lean_nat_dec_le(v_k_26_, v_k_33_);
if (v___x_43_ == 0)
{
lean_dec(v_k_33_);
v___y_28_ = v_k_26_;
goto v___jp_27_;
}
else
{
lean_dec(v_k_26_);
v___y_28_ = v_k_33_;
goto v___jp_27_;
}
}
}
}
else
{
lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_54_; 
lean_inc(v_m_22_);
lean_inc_ref(v_p_21_);
v_isSharedCheck_54_ = !lean_is_exclusive(v_x_19_);
if (v_isSharedCheck_54_ == 0)
{
lean_object* v_unused_55_; lean_object* v_unused_56_; 
v_unused_55_ = lean_ctor_get(v_x_19_, 1);
lean_dec(v_unused_55_);
v_unused_56_ = lean_ctor_get(v_x_19_, 0);
lean_dec(v_unused_56_);
v___x_48_ = v_x_19_;
v_isShared_49_ = v_isSharedCheck_54_;
goto v_resetjp_47_;
}
else
{
lean_dec(v_x_19_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_54_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_50_; lean_object* v___x_52_; 
v___x_50_ = l_Lean_Grind_CommRing_Mon_lcm(v_m_22_, v_x_20_);
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 1, v___x_50_);
v___x_52_ = v___x_48_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_p_21_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v___x_50_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
v___jp_27_:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v_x_25_);
lean_ctor_set(v___x_29_, 1, v___y_28_);
v___x_30_ = l_Lean_Grind_CommRing_Mon_lcm(v_m_22_, v_m_24_);
v___x_31_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_31_, 0, v___x_29_);
lean_ctor_set(v___x_31_, 1, v___x_30_);
return v___x_31_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_divides(lean_object* v_x_57_, lean_object* v_x_58_){
_start:
{
if (lean_obj_tag(v_x_57_) == 0)
{
uint8_t v___x_59_; 
v___x_59_ = 1;
return v___x_59_;
}
else
{
if (lean_obj_tag(v_x_58_) == 0)
{
uint8_t v___x_60_; 
v___x_60_ = 0;
return v___x_60_;
}
else
{
lean_object* v_p_61_; lean_object* v_p_62_; lean_object* v_m_63_; lean_object* v_m_64_; lean_object* v_x_65_; lean_object* v_k_66_; lean_object* v_x_67_; lean_object* v_k_68_; uint8_t v___x_69_; 
v_p_61_ = lean_ctor_get(v_x_57_, 0);
v_p_62_ = lean_ctor_get(v_x_58_, 0);
v_m_63_ = lean_ctor_get(v_x_57_, 1);
v_m_64_ = lean_ctor_get(v_x_58_, 1);
v_x_65_ = lean_ctor_get(v_p_61_, 0);
v_k_66_ = lean_ctor_get(v_p_61_, 1);
v_x_67_ = lean_ctor_get(v_p_62_, 0);
v_k_68_ = lean_ctor_get(v_p_62_, 1);
v___x_69_ = lean_nat_dec_lt(v_x_65_, v_x_67_);
if (v___x_69_ == 0)
{
uint8_t v___x_70_; 
v___x_70_ = lean_nat_dec_eq(v_x_65_, v_x_67_);
if (v___x_70_ == 0)
{
v_x_58_ = v_m_64_;
goto _start;
}
else
{
uint8_t v___x_72_; 
v___x_72_ = lean_nat_dec_le(v_k_66_, v_k_68_);
if (v___x_72_ == 0)
{
return v___x_72_;
}
else
{
v_x_57_ = v_m_63_;
v_x_58_ = v_m_64_;
goto _start;
}
}
}
else
{
uint8_t v___x_74_; 
v___x_74_ = 0;
return v___x_74_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_divides___boxed(lean_object* v_x_75_, lean_object* v_x_76_){
_start:
{
uint8_t v_res_77_; lean_object* v_r_78_; 
v_res_77_ = l_Lean_Grind_CommRing_Mon_divides(v_x_75_, v_x_76_);
lean_dec(v_x_76_);
lean_dec(v_x_75_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_div(lean_object* v_x_79_, lean_object* v_x_80_){
_start:
{
if (lean_obj_tag(v_x_80_) == 0)
{
return v_x_79_;
}
else
{
if (lean_obj_tag(v_x_79_) == 0)
{
lean_dec_ref_known(v_x_80_, 2);
return v_x_79_;
}
else
{
lean_object* v_p_81_; lean_object* v_p_82_; lean_object* v_m_83_; lean_object* v_m_84_; lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_114_; 
v_p_81_ = lean_ctor_get(v_x_79_, 0);
lean_inc_ref(v_p_81_);
v_p_82_ = lean_ctor_get(v_x_80_, 0);
lean_inc_ref(v_p_82_);
v_m_83_ = lean_ctor_get(v_x_80_, 1);
v_m_84_ = lean_ctor_get(v_x_79_, 1);
v_isSharedCheck_114_ = !lean_is_exclusive(v_x_79_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; 
v_unused_115_ = lean_ctor_get(v_x_79_, 0);
lean_dec(v_unused_115_);
v___x_86_ = v_x_79_;
v_isShared_87_ = v_isSharedCheck_114_;
goto v_resetjp_85_;
}
else
{
lean_inc(v_m_84_);
lean_dec(v_x_79_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_114_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v_x_88_; lean_object* v_k_89_; lean_object* v_x_90_; lean_object* v_k_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_113_; 
v_x_88_ = lean_ctor_get(v_p_81_, 0);
v_k_89_ = lean_ctor_get(v_p_81_, 1);
v_x_90_ = lean_ctor_get(v_p_82_, 0);
v_k_91_ = lean_ctor_get(v_p_82_, 1);
v_isSharedCheck_113_ = !lean_is_exclusive(v_p_82_);
if (v_isSharedCheck_113_ == 0)
{
v___x_93_ = v_p_82_;
v_isShared_94_ = v_isSharedCheck_113_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_k_91_);
lean_inc(v_x_90_);
lean_dec(v_p_82_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_113_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
uint8_t v___x_95_; 
v___x_95_ = lean_nat_dec_lt(v_x_88_, v_x_90_);
if (v___x_95_ == 0)
{
uint8_t v___x_96_; 
lean_inc(v_k_89_);
lean_inc(v_x_88_);
lean_inc(v_m_83_);
lean_dec_ref(v_p_81_);
lean_dec_ref_known(v_x_80_, 2);
v___x_96_ = lean_nat_dec_eq(v_x_88_, v_x_90_);
lean_dec(v_x_90_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
lean_del_object(v___x_93_);
lean_dec(v_k_91_);
lean_dec(v_k_89_);
lean_dec(v_x_88_);
lean_del_object(v___x_86_);
lean_dec(v_m_84_);
lean_dec(v_m_83_);
v___x_97_ = lean_box(0);
return v___x_97_;
}
else
{
lean_object* v_k_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v_k_98_ = lean_nat_sub(v_k_89_, v_k_91_);
lean_dec(v_k_91_);
lean_dec(v_k_89_);
v___x_99_ = lean_unsigned_to_nat(0u);
v___x_100_ = lean_nat_dec_eq(v_k_98_, v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_102_; 
if (v_isShared_94_ == 0)
{
lean_ctor_set(v___x_93_, 1, v_k_98_);
lean_ctor_set(v___x_93_, 0, v_x_88_);
v___x_102_ = v___x_93_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_x_88_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_k_98_);
v___x_102_ = v_reuseFailAlloc_107_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
lean_object* v___x_103_; lean_object* v___x_105_; 
v___x_103_ = l_Lean_Grind_CommRing_Mon_div(v_m_84_, v_m_83_);
if (v_isShared_87_ == 0)
{
lean_ctor_set(v___x_86_, 1, v___x_103_);
lean_ctor_set(v___x_86_, 0, v___x_102_);
v___x_105_ = v___x_86_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v___x_103_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
else
{
lean_dec(v_k_98_);
lean_del_object(v___x_93_);
lean_dec(v_x_88_);
lean_del_object(v___x_86_);
v_x_79_ = v_m_84_;
v_x_80_ = v_m_83_;
goto _start;
}
}
}
else
{
lean_object* v___x_109_; lean_object* v___x_111_; 
lean_del_object(v___x_93_);
lean_dec(v_k_91_);
lean_dec(v_x_90_);
v___x_109_ = l_Lean_Grind_CommRing_Mon_div(v_m_84_, v_x_80_);
if (v_isShared_87_ == 0)
{
lean_ctor_set(v___x_86_, 1, v___x_109_);
v___x_111_ = v___x_86_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_p_81_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v___x_109_);
v___x_111_ = v_reuseFailAlloc_112_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
return v___x_111_;
}
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_coprime(lean_object* v_x_116_, lean_object* v_x_117_){
_start:
{
if (lean_obj_tag(v_x_116_) == 0)
{
uint8_t v___x_118_; 
v___x_118_ = 1;
return v___x_118_;
}
else
{
if (lean_obj_tag(v_x_117_) == 0)
{
uint8_t v___x_119_; 
v___x_119_ = 1;
return v___x_119_;
}
else
{
lean_object* v_p_120_; lean_object* v_p_121_; lean_object* v_m_122_; lean_object* v_m_123_; lean_object* v_x_124_; lean_object* v_x_125_; uint8_t v___x_126_; 
v_p_120_ = lean_ctor_get(v_x_116_, 0);
v_p_121_ = lean_ctor_get(v_x_117_, 0);
v_m_122_ = lean_ctor_get(v_x_116_, 1);
v_m_123_ = lean_ctor_get(v_x_117_, 1);
v_x_124_ = lean_ctor_get(v_p_120_, 0);
v_x_125_ = lean_ctor_get(v_p_121_, 0);
v___x_126_ = lean_nat_dec_lt(v_x_124_, v_x_125_);
if (v___x_126_ == 0)
{
uint8_t v___x_127_; 
v___x_127_ = lean_nat_dec_eq(v_x_124_, v_x_125_);
if (v___x_127_ == 0)
{
v_x_117_ = v_m_123_;
goto _start;
}
else
{
return v___x_126_;
}
}
else
{
v_x_116_ = v_m_122_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_coprime___boxed(lean_object* v_x_130_, lean_object* v_x_131_){
_start:
{
uint8_t v_res_132_; lean_object* v_r_133_; 
v_res_132_ = l_Lean_Grind_CommRing_Mon_coprime(v_x_130_, v_x_131_);
lean_dec(v_x_131_);
lean_dec(v_x_130_);
v_r_133_ = lean_box(v_res_132_);
return v_r_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_x27(lean_object* v_p_134_, lean_object* v_k_135_, lean_object* v_char_x3f_136_){
_start:
{
if (lean_obj_tag(v_char_x3f_136_) == 0)
{
lean_object* v___x_137_; 
v___x_137_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_135_, v_p_134_);
return v___x_137_;
}
else
{
lean_object* v_val_138_; lean_object* v___x_139_; 
v_val_138_ = lean_ctor_get(v_char_x3f_136_, 0);
lean_inc(v_val_138_);
lean_dec_ref_known(v_char_x3f_136_, 1);
v___x_139_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_135_, v_p_134_, v_val_138_);
return v___x_139_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_x27___boxed(lean_object* v_p_140_, lean_object* v_k_141_, lean_object* v_char_x3f_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lean_Grind_CommRing_Poly_mulConst_x27(v_p_140_, v_k_141_, v_char_x3f_142_);
lean_dec(v_k_141_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_x27(lean_object* v_p_144_, lean_object* v_k_145_, lean_object* v_m_146_, lean_object* v_char_x3f_147_){
_start:
{
if (lean_obj_tag(v_char_x3f_147_) == 0)
{
lean_object* v___x_148_; 
v___x_148_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_145_, v_m_146_, v_p_144_);
return v___x_148_;
}
else
{
lean_object* v_val_149_; lean_object* v___x_150_; 
v_val_149_ = lean_ctor_get(v_char_x3f_147_, 0);
lean_inc(v_val_149_);
lean_dec_ref_known(v_char_x3f_147_, 1);
v___x_150_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_145_, v_m_146_, v_p_144_, v_val_149_);
return v___x_150_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_x27___boxed(lean_object* v_p_151_, lean_object* v_k_152_, lean_object* v_m_153_, lean_object* v_char_x3f_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_Grind_CommRing_Poly_mulMon_x27(v_p_151_, v_k_152_, v_m_153_, v_char_x3f_154_);
lean_dec(v_k_152_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_x27(lean_object* v_p_u2081_156_, lean_object* v_p_u2082_157_, lean_object* v_char_x3f_158_){
_start:
{
if (lean_obj_tag(v_char_x3f_158_) == 0)
{
lean_object* v___x_159_; 
v___x_159_ = l_Lean_Grind_CommRing_Poly_combine(v_p_u2081_156_, v_p_u2082_157_);
return v___x_159_;
}
else
{
lean_object* v_val_160_; lean_object* v___x_161_; 
v_val_160_ = lean_ctor_get(v_char_x3f_158_, 0);
lean_inc(v_val_160_);
lean_dec_ref_known(v_char_x3f_158_, 1);
v___x_161_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_u2081_156_, v_p_u2082_157_, v_val_160_);
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Poly_spol_spec__0(lean_object* v_a_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = lean_nat_to_int(v_a_162_);
return v___x_163_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spol___closed__0(void){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_164_ = lean_unsigned_to_nat(0u);
v___x_165_ = lean_nat_to_int(v___x_164_);
return v___x_165_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spol___closed__1(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
return v___x_167_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spol___closed__2(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_168_ = lean_box(0);
v___x_169_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_170_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__1, &l_Lean_Grind_CommRing_Poly_spol___closed__1_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__1);
v___x_171_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_171_, 0, v___x_170_);
lean_ctor_set(v___x_171_, 1, v___x_169_);
lean_ctor_set(v___x_171_, 2, v___x_168_);
lean_ctor_set(v___x_171_, 3, v___x_169_);
lean_ctor_set(v___x_171_, 4, v___x_168_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_spol(lean_object* v_p_u2081_172_, lean_object* v_p_u2082_173_, lean_object* v_char_x3f_174_){
_start:
{
if (lean_obj_tag(v_p_u2081_172_) == 0)
{
lean_dec_ref_known(v_p_u2081_172_, 1);
lean_dec(v_char_x3f_174_);
lean_dec_ref(v_p_u2082_173_);
goto v___jp_175_;
}
else
{
if (lean_obj_tag(v_p_u2082_173_) == 0)
{
lean_dec_ref_known(v_p_u2082_173_, 1);
lean_dec_ref_known(v_p_u2081_172_, 3);
lean_dec(v_char_x3f_174_);
goto v___jp_175_;
}
else
{
lean_object* v_k_177_; lean_object* v_v_178_; lean_object* v_p_179_; lean_object* v_k_180_; lean_object* v_v_181_; lean_object* v_p_182_; lean_object* v_m_183_; lean_object* v_m_u2081_184_; lean_object* v_m_u2082_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v_g_188_; lean_object* v___x_189_; lean_object* v_c_u2081_190_; lean_object* v___x_191_; lean_object* v_c_u2082_192_; lean_object* v_p_u2081_193_; lean_object* v_p_u2082_194_; lean_object* v_spol_195_; lean_object* v___x_196_; 
v_k_177_ = lean_ctor_get(v_p_u2081_172_, 0);
lean_inc(v_k_177_);
v_v_178_ = lean_ctor_get(v_p_u2081_172_, 1);
lean_inc_n(v_v_178_, 2);
v_p_179_ = lean_ctor_get(v_p_u2081_172_, 2);
lean_inc_ref(v_p_179_);
lean_dec_ref_known(v_p_u2081_172_, 3);
v_k_180_ = lean_ctor_get(v_p_u2082_173_, 0);
lean_inc(v_k_180_);
v_v_181_ = lean_ctor_get(v_p_u2082_173_, 1);
lean_inc_n(v_v_181_, 2);
v_p_182_ = lean_ctor_get(v_p_u2082_173_, 2);
lean_inc_ref(v_p_182_);
lean_dec_ref_known(v_p_u2082_173_, 3);
v_m_183_ = l_Lean_Grind_CommRing_Mon_lcm(v_v_178_, v_v_181_);
lean_inc(v_m_183_);
v_m_u2081_184_ = l_Lean_Grind_CommRing_Mon_div(v_m_183_, v_v_178_);
v_m_u2082_185_ = l_Lean_Grind_CommRing_Mon_div(v_m_183_, v_v_181_);
v___x_186_ = lean_nat_abs(v_k_177_);
v___x_187_ = lean_nat_abs(v_k_180_);
v_g_188_ = lean_nat_gcd(v___x_186_, v___x_187_);
lean_dec(v___x_187_);
lean_dec(v___x_186_);
v___x_189_ = lean_nat_to_int(v_g_188_);
v_c_u2081_190_ = lean_int_ediv(v_k_180_, v___x_189_);
lean_dec(v_k_180_);
v___x_191_ = lean_int_neg(v_k_177_);
lean_dec(v_k_177_);
v_c_u2082_192_ = lean_int_ediv(v___x_191_, v___x_189_);
lean_dec(v___x_189_);
lean_dec(v___x_191_);
lean_inc_n(v_char_x3f_174_, 2);
lean_inc(v_m_u2081_184_);
v_p_u2081_193_ = l_Lean_Grind_CommRing_Poly_mulMon_x27(v_p_179_, v_c_u2081_190_, v_m_u2081_184_, v_char_x3f_174_);
lean_inc(v_m_u2082_185_);
v_p_u2082_194_ = l_Lean_Grind_CommRing_Poly_mulMon_x27(v_p_182_, v_c_u2082_192_, v_m_u2082_185_, v_char_x3f_174_);
v_spol_195_ = l_Lean_Grind_CommRing_Poly_combine_x27(v_p_u2081_193_, v_p_u2082_194_, v_char_x3f_174_);
v___x_196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_196_, 0, v_spol_195_);
lean_ctor_set(v___x_196_, 1, v_c_u2081_190_);
lean_ctor_set(v___x_196_, 2, v_m_u2081_184_);
lean_ctor_set(v___x_196_, 3, v_c_u2082_192_);
lean_ctor_set(v___x_196_, 4, v_m_u2082_185_);
return v___x_196_;
}
}
v___jp_175_:
{
lean_object* v___x_176_; 
v___x_176_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__2, &l_Lean_Grind_CommRing_Poly_spol___closed__2_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__2);
return v___x_176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object* v_x_197_){
_start:
{
if (lean_obj_tag(v_x_197_) == 0)
{
lean_object* v___x_198_; 
v___x_198_ = lean_unsigned_to_nat(0u);
return v___x_198_;
}
else
{
lean_object* v_v_199_; lean_object* v___x_200_; 
v_v_199_ = lean_ctor_get(v_x_197_, 1);
v___x_200_ = l_Lean_Grind_CommRing_Mon_degree(v_v_199_);
return v___x_200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_degree___boxed(lean_object* v_x_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Grind_CommRing_Poly_degree(v_x_201_);
lean_dec_ref(v_x_201_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(lean_object* v_p_203_, lean_object* v_acc_204_){
_start:
{
if (lean_obj_tag(v_p_203_) == 0)
{
return v_acc_204_;
}
else
{
lean_object* v_p_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v_p_205_ = lean_ctor_get(v_p_203_, 2);
v___x_206_ = lean_unsigned_to_nat(1u);
v___x_207_ = lean_nat_add(v_acc_204_, v___x_206_);
lean_dec(v_acc_204_);
v_p_203_ = v_p_205_;
v_acc_204_ = v___x_207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go___boxed(lean_object* v_p_209_, lean_object* v_acc_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(v_p_209_, v_acc_210_);
lean_dec_ref(v_p_209_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_numTerms(lean_object* v_p_212_){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = lean_unsigned_to_nat(0u);
v___x_214_ = l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(v_p_212_, v___x_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_numTerms___boxed(lean_object* v_p_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l_Lean_Grind_CommRing_Poly_numTerms(v_p_215_);
lean_dec_ref(v_p_215_);
return v_res_216_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_divides(lean_object* v_p_217_, lean_object* v_m_218_){
_start:
{
if (lean_obj_tag(v_p_217_) == 0)
{
uint8_t v___x_219_; 
v___x_219_ = 1;
return v___x_219_;
}
else
{
lean_object* v_v_220_; uint8_t v___x_221_; 
v_v_220_ = lean_ctor_get(v_p_217_, 1);
v___x_221_ = l_Lean_Grind_CommRing_Mon_divides(v_v_220_, v_m_218_);
return v___x_221_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divides___boxed(lean_object* v_p_222_, lean_object* v_m_223_){
_start:
{
uint8_t v_res_224_; lean_object* v_r_225_; 
v_res_224_ = l_Lean_Grind_CommRing_Poly_divides(v_p_222_, v_m_223_);
lean_dec(v_m_223_);
lean_dec_ref(v_p_222_);
v_r_225_ = lean_box(v_res_224_);
return v_r_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lc(lean_object* v_x_226_){
_start:
{
lean_object* v_k_227_; 
v_k_227_ = lean_ctor_get(v_x_226_, 0);
lean_inc(v_k_227_);
return v_k_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lc___boxed(lean_object* v_x_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Lean_Grind_CommRing_Poly_lc(v_x_228_);
lean_dec_ref(v_x_228_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lm(lean_object* v_x_230_){
_start:
{
if (lean_obj_tag(v_x_230_) == 0)
{
lean_object* v___x_231_; 
v___x_231_ = lean_box(0);
return v___x_231_;
}
else
{
lean_object* v_v_232_; 
v_v_232_ = lean_ctor_get(v_x_230_, 1);
lean_inc(v_v_232_);
return v_v_232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lm___boxed(lean_object* v_x_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Lean_Grind_CommRing_Poly_lm(v_x_233_);
lean_dec_ref(v_x_233_);
return v_res_234_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isZero(lean_object* v_x_235_){
_start:
{
if (lean_obj_tag(v_x_235_) == 0)
{
lean_object* v_k_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v_k_236_ = lean_ctor_get(v_x_235_, 0);
v___x_237_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_238_ = lean_int_dec_eq(v_k_236_, v___x_237_);
return v___x_238_;
}
else
{
uint8_t v___x_239_; 
v___x_239_ = 0;
return v___x_239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isZero___boxed(lean_object* v_x_240_){
_start:
{
uint8_t v_res_241_; lean_object* v_r_242_; 
v_res_241_ = l_Lean_Grind_CommRing_Poly_isZero(v_x_240_);
lean_dec_ref(v_x_240_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_getConst(lean_object* v_x_243_){
_start:
{
if (lean_obj_tag(v_x_243_) == 0)
{
lean_object* v_k_244_; 
v_k_244_ = lean_ctor_get(v_x_243_, 0);
lean_inc(v_k_244_);
return v_k_244_;
}
else
{
lean_object* v_p_245_; 
v_p_245_ = lean_ctor_get(v_x_243_, 2);
v_x_243_ = v_p_245_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_getConst___boxed(lean_object* v_x_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_Grind_CommRing_Poly_getConst(v_x_247_);
lean_dec_ref(v_x_247_);
return v_res_248_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_checkCoeffs(lean_object* v_x_249_){
_start:
{
if (lean_obj_tag(v_x_249_) == 0)
{
uint8_t v___x_250_; 
v___x_250_ = 1;
return v___x_250_;
}
else
{
lean_object* v_k_251_; lean_object* v_p_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v_k_251_ = lean_ctor_get(v_x_249_, 0);
v_p_252_ = lean_ctor_get(v_x_249_, 2);
v___x_253_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_254_ = lean_int_dec_eq(v_k_251_, v___x_253_);
if (v___x_254_ == 0)
{
v_x_249_ = v_p_252_;
goto _start;
}
else
{
uint8_t v___x_256_; 
v___x_256_ = 0;
return v___x_256_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_checkCoeffs___boxed(lean_object* v_x_257_){
_start:
{
uint8_t v_res_258_; lean_object* v_r_259_; 
v_res_258_ = l_Lean_Grind_CommRing_Poly_checkCoeffs(v_x_257_);
lean_dec_ref(v_x_257_);
v_r_259_ = lean_box(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_checkNoUnitMon(lean_object* v_x_260_){
_start:
{
if (lean_obj_tag(v_x_260_) == 0)
{
uint8_t v___x_261_; 
v___x_261_ = 1;
return v___x_261_;
}
else
{
lean_object* v_v_262_; 
v_v_262_ = lean_ctor_get(v_x_260_, 1);
if (lean_obj_tag(v_v_262_) == 0)
{
uint8_t v___x_263_; 
v___x_263_ = 0;
return v___x_263_;
}
else
{
lean_object* v_p_264_; 
v_p_264_ = lean_ctor_get(v_x_260_, 2);
v_x_260_ = v_p_264_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_checkNoUnitMon___boxed(lean_object* v_x_266_){
_start:
{
uint8_t v_res_267_; lean_object* v_r_268_; 
v_res_267_ = l_Lean_Grind_CommRing_Poly_checkNoUnitMon(v_x_266_);
lean_dec_ref(v_x_266_);
v_r_268_ = lean_box(v_res_267_);
return v_r_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_size(lean_object* v_x_269_){
_start:
{
if (lean_obj_tag(v_x_269_) == 0)
{
lean_object* v___x_270_; 
v___x_270_ = lean_unsigned_to_nat(0u);
return v___x_270_;
}
else
{
lean_object* v_m_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v_m_271_ = lean_ctor_get(v_x_269_, 1);
v___x_272_ = l_Lean_Grind_CommRing_Mon_size(v_m_271_);
v___x_273_ = lean_unsigned_to_nat(1u);
v___x_274_ = lean_nat_add(v___x_272_, v___x_273_);
lean_dec(v___x_272_);
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_size___boxed(lean_object* v_x_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l_Lean_Grind_CommRing_Mon_size(v_x_275_);
lean_dec(v_x_275_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_size(lean_object* v_x_277_){
_start:
{
if (lean_obj_tag(v_x_277_) == 0)
{
lean_object* v___x_278_; 
v___x_278_ = lean_unsigned_to_nat(1u);
return v___x_278_;
}
else
{
lean_object* v_v_279_; lean_object* v_p_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v_v_279_ = lean_ctor_get(v_x_277_, 1);
v_p_280_ = lean_ctor_get(v_x_277_, 2);
v___x_281_ = l_Lean_Grind_CommRing_Mon_size(v_v_279_);
v___x_282_ = lean_unsigned_to_nat(1u);
v___x_283_ = lean_nat_add(v___x_281_, v___x_282_);
lean_dec(v___x_281_);
v___x_284_ = l_Lean_Grind_CommRing_Poly_size(v_p_280_);
v___x_285_ = lean_nat_add(v___x_283_, v___x_284_);
lean_dec(v___x_284_);
lean_dec(v___x_283_);
return v___x_285_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_size___boxed(lean_object* v_x_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_Grind_CommRing_Poly_size(v_x_286_);
lean_dec_ref(v_x_286_);
return v_res_287_;
}
}
lean_object* runtime_initialize_Init_Grind_Ring_CommSolver(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Gcd(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ring_CommSolver(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Gcd(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ring_CommSolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_Poly(builtin);
}
#ifdef __cplusplus
}
#endif
