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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Mon_sharesVar_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Mon_sharesVar_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Mon_sharesVar_match__3_splitter___redArg(lean_object* v_x_19_, lean_object* v_x_20_, lean_object* v_h__1_21_, lean_object* v_h__2_22_, lean_object* v_h__3_23_){
_start:
{
if (lean_obj_tag(v_x_19_) == 0)
{
lean_object* v___x_24_; 
lean_dec(v_h__3_23_);
lean_dec(v_h__2_22_);
v___x_24_ = lean_apply_1(v_h__1_21_, v_x_20_);
return v___x_24_;
}
else
{
lean_dec(v_h__1_21_);
if (lean_obj_tag(v_x_20_) == 0)
{
lean_object* v___x_25_; 
lean_dec(v_h__3_23_);
v___x_25_ = lean_apply_2(v_h__2_22_, v_x_19_, lean_box(0));
return v___x_25_;
}
else
{
lean_object* v_p_26_; lean_object* v_m_27_; lean_object* v_p_28_; lean_object* v_m_29_; lean_object* v___x_30_; 
lean_dec(v_h__2_22_);
v_p_26_ = lean_ctor_get(v_x_19_, 0);
lean_inc_ref(v_p_26_);
v_m_27_ = lean_ctor_get(v_x_19_, 1);
lean_inc(v_m_27_);
lean_dec_ref_known(v_x_19_, 2);
v_p_28_ = lean_ctor_get(v_x_20_, 0);
lean_inc_ref(v_p_28_);
v_m_29_ = lean_ctor_get(v_x_20_, 1);
lean_inc(v_m_29_);
lean_dec_ref_known(v_x_20_, 2);
v___x_30_ = lean_apply_4(v_h__3_23_, v_p_26_, v_m_27_, v_p_28_, v_m_29_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Mon_sharesVar_match__3_splitter(lean_object* v_motive_31_, lean_object* v_x_32_, lean_object* v_x_33_, lean_object* v_h__1_34_, lean_object* v_h__2_35_, lean_object* v_h__3_36_){
_start:
{
if (lean_obj_tag(v_x_32_) == 0)
{
lean_object* v___x_37_; 
lean_dec(v_h__3_36_);
lean_dec(v_h__2_35_);
v___x_37_ = lean_apply_1(v_h__1_34_, v_x_33_);
return v___x_37_;
}
else
{
lean_dec(v_h__1_34_);
if (lean_obj_tag(v_x_33_) == 0)
{
lean_object* v___x_38_; 
lean_dec(v_h__3_36_);
v___x_38_ = lean_apply_2(v_h__2_35_, v_x_32_, lean_box(0));
return v___x_38_;
}
else
{
lean_object* v_p_39_; lean_object* v_m_40_; lean_object* v_p_41_; lean_object* v_m_42_; lean_object* v___x_43_; 
lean_dec(v_h__2_35_);
v_p_39_ = lean_ctor_get(v_x_32_, 0);
lean_inc_ref(v_p_39_);
v_m_40_ = lean_ctor_get(v_x_32_, 1);
lean_inc(v_m_40_);
lean_dec_ref_known(v_x_32_, 2);
v_p_41_ = lean_ctor_get(v_x_33_, 0);
lean_inc_ref(v_p_41_);
v_m_42_ = lean_ctor_get(v_x_33_, 1);
lean_inc(v_m_42_);
lean_dec_ref_known(v_x_33_, 2);
v___x_43_ = lean_apply_4(v_h__3_36_, v_p_39_, v_m_40_, v_p_41_, v_m_42_);
return v___x_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_lcm(lean_object* v_x_44_, lean_object* v_x_45_){
_start:
{
if (lean_obj_tag(v_x_44_) == 0)
{
return v_x_45_;
}
else
{
if (lean_obj_tag(v_x_45_) == 0)
{
return v_x_44_;
}
else
{
lean_object* v_p_46_; lean_object* v_m_47_; lean_object* v_p_48_; lean_object* v_m_49_; lean_object* v_x_50_; lean_object* v_k_51_; lean_object* v___y_53_; lean_object* v_x_57_; lean_object* v_k_58_; uint8_t v___x_59_; 
v_p_46_ = lean_ctor_get(v_x_44_, 0);
v_m_47_ = lean_ctor_get(v_x_44_, 1);
v_p_48_ = lean_ctor_get(v_x_45_, 0);
v_m_49_ = lean_ctor_get(v_x_45_, 1);
v_x_50_ = lean_ctor_get(v_p_46_, 0);
v_k_51_ = lean_ctor_get(v_p_46_, 1);
v_x_57_ = lean_ctor_get(v_p_48_, 0);
v_k_58_ = lean_ctor_get(v_p_48_, 1);
v___x_59_ = lean_nat_dec_lt(v_x_50_, v_x_57_);
if (v___x_59_ == 0)
{
lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_69_; 
lean_inc(v_m_49_);
lean_inc_ref(v_p_48_);
v_isSharedCheck_69_ = !lean_is_exclusive(v_x_45_);
if (v_isSharedCheck_69_ == 0)
{
lean_object* v_unused_70_; lean_object* v_unused_71_; 
v_unused_70_ = lean_ctor_get(v_x_45_, 1);
lean_dec(v_unused_70_);
v_unused_71_ = lean_ctor_get(v_x_45_, 0);
lean_dec(v_unused_71_);
v___x_61_ = v_x_45_;
v_isShared_62_ = v_isSharedCheck_69_;
goto v_resetjp_60_;
}
else
{
lean_dec(v_x_45_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_69_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
uint8_t v___x_63_; 
v___x_63_ = lean_nat_dec_eq(v_x_50_, v_x_57_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_64_ = l_Lean_Grind_CommRing_Mon_lcm(v_x_44_, v_m_49_);
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 1, v___x_64_);
v___x_66_ = v___x_61_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_p_48_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_64_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
else
{
uint8_t v___x_68_; 
lean_inc(v_k_58_);
lean_inc(v_k_51_);
lean_inc(v_x_50_);
lean_inc(v_m_47_);
lean_del_object(v___x_61_);
lean_dec_ref(v_p_48_);
lean_dec_ref_known(v_x_44_, 2);
v___x_68_ = lean_nat_dec_le(v_k_51_, v_k_58_);
if (v___x_68_ == 0)
{
lean_dec(v_k_58_);
v___y_53_ = v_k_51_;
goto v___jp_52_;
}
else
{
lean_dec(v_k_51_);
v___y_53_ = v_k_58_;
goto v___jp_52_;
}
}
}
}
else
{
lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_79_; 
lean_inc(v_m_47_);
lean_inc_ref(v_p_46_);
v_isSharedCheck_79_ = !lean_is_exclusive(v_x_44_);
if (v_isSharedCheck_79_ == 0)
{
lean_object* v_unused_80_; lean_object* v_unused_81_; 
v_unused_80_ = lean_ctor_get(v_x_44_, 1);
lean_dec(v_unused_80_);
v_unused_81_ = lean_ctor_get(v_x_44_, 0);
lean_dec(v_unused_81_);
v___x_73_ = v_x_44_;
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
else
{
lean_dec(v_x_44_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_75_ = l_Lean_Grind_CommRing_Mon_lcm(v_m_47_, v_x_45_);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___x_75_);
v___x_77_ = v___x_73_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v_p_46_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v___x_75_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
v___jp_52_:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_54_, 0, v_x_50_);
lean_ctor_set(v___x_54_, 1, v___y_53_);
v___x_55_ = l_Lean_Grind_CommRing_Mon_lcm(v_m_47_, v_m_49_);
v___x_56_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_54_);
lean_ctor_set(v___x_56_, 1, v___x_55_);
return v___x_56_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_divides(lean_object* v_x_82_, lean_object* v_x_83_){
_start:
{
if (lean_obj_tag(v_x_82_) == 0)
{
uint8_t v___x_84_; 
v___x_84_ = 1;
return v___x_84_;
}
else
{
if (lean_obj_tag(v_x_83_) == 0)
{
uint8_t v___x_85_; 
v___x_85_ = 0;
return v___x_85_;
}
else
{
lean_object* v_p_86_; lean_object* v_p_87_; lean_object* v_m_88_; lean_object* v_m_89_; lean_object* v_x_90_; lean_object* v_k_91_; lean_object* v_x_92_; lean_object* v_k_93_; uint8_t v___x_94_; 
v_p_86_ = lean_ctor_get(v_x_82_, 0);
v_p_87_ = lean_ctor_get(v_x_83_, 0);
v_m_88_ = lean_ctor_get(v_x_82_, 1);
v_m_89_ = lean_ctor_get(v_x_83_, 1);
v_x_90_ = lean_ctor_get(v_p_86_, 0);
v_k_91_ = lean_ctor_get(v_p_86_, 1);
v_x_92_ = lean_ctor_get(v_p_87_, 0);
v_k_93_ = lean_ctor_get(v_p_87_, 1);
v___x_94_ = lean_nat_dec_lt(v_x_90_, v_x_92_);
if (v___x_94_ == 0)
{
uint8_t v___x_95_; 
v___x_95_ = lean_nat_dec_eq(v_x_90_, v_x_92_);
if (v___x_95_ == 0)
{
v_x_83_ = v_m_89_;
goto _start;
}
else
{
uint8_t v___x_97_; 
v___x_97_ = lean_nat_dec_le(v_k_91_, v_k_93_);
if (v___x_97_ == 0)
{
return v___x_97_;
}
else
{
v_x_82_ = v_m_88_;
v_x_83_ = v_m_89_;
goto _start;
}
}
}
else
{
uint8_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_divides___boxed(lean_object* v_x_100_, lean_object* v_x_101_){
_start:
{
uint8_t v_res_102_; lean_object* v_r_103_; 
v_res_102_ = l_Lean_Grind_CommRing_Mon_divides(v_x_100_, v_x_101_);
lean_dec(v_x_101_);
lean_dec(v_x_100_);
v_r_103_ = lean_box(v_res_102_);
return v_r_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_div(lean_object* v_x_104_, lean_object* v_x_105_){
_start:
{
if (lean_obj_tag(v_x_105_) == 0)
{
return v_x_104_;
}
else
{
if (lean_obj_tag(v_x_104_) == 0)
{
lean_dec_ref_known(v_x_105_, 2);
return v_x_104_;
}
else
{
lean_object* v_p_106_; lean_object* v_p_107_; lean_object* v_m_108_; lean_object* v_m_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_139_; 
v_p_106_ = lean_ctor_get(v_x_104_, 0);
lean_inc_ref(v_p_106_);
v_p_107_ = lean_ctor_get(v_x_105_, 0);
lean_inc_ref(v_p_107_);
v_m_108_ = lean_ctor_get(v_x_105_, 1);
v_m_109_ = lean_ctor_get(v_x_104_, 1);
v_isSharedCheck_139_ = !lean_is_exclusive(v_x_104_);
if (v_isSharedCheck_139_ == 0)
{
lean_object* v_unused_140_; 
v_unused_140_ = lean_ctor_get(v_x_104_, 0);
lean_dec(v_unused_140_);
v___x_111_ = v_x_104_;
v_isShared_112_ = v_isSharedCheck_139_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_m_109_);
lean_dec(v_x_104_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_139_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v_x_113_; lean_object* v_k_114_; lean_object* v_x_115_; lean_object* v_k_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_138_; 
v_x_113_ = lean_ctor_get(v_p_106_, 0);
v_k_114_ = lean_ctor_get(v_p_106_, 1);
v_x_115_ = lean_ctor_get(v_p_107_, 0);
v_k_116_ = lean_ctor_get(v_p_107_, 1);
v_isSharedCheck_138_ = !lean_is_exclusive(v_p_107_);
if (v_isSharedCheck_138_ == 0)
{
v___x_118_ = v_p_107_;
v_isShared_119_ = v_isSharedCheck_138_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_k_116_);
lean_inc(v_x_115_);
lean_dec(v_p_107_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_138_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
uint8_t v___x_120_; 
v___x_120_ = lean_nat_dec_lt(v_x_113_, v_x_115_);
if (v___x_120_ == 0)
{
uint8_t v___x_121_; 
lean_inc(v_k_114_);
lean_inc(v_x_113_);
lean_inc(v_m_108_);
lean_dec_ref(v_p_106_);
lean_dec_ref_known(v_x_105_, 2);
v___x_121_ = lean_nat_dec_eq(v_x_113_, v_x_115_);
lean_dec(v_x_115_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; 
lean_del_object(v___x_118_);
lean_dec(v_k_116_);
lean_dec(v_k_114_);
lean_dec(v_x_113_);
lean_del_object(v___x_111_);
lean_dec(v_m_109_);
lean_dec(v_m_108_);
v___x_122_ = lean_box(0);
return v___x_122_;
}
else
{
lean_object* v_k_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v_k_123_ = lean_nat_sub(v_k_114_, v_k_116_);
lean_dec(v_k_116_);
lean_dec(v_k_114_);
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = lean_nat_dec_eq(v_k_123_, v___x_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_127_; 
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 1, v_k_123_);
lean_ctor_set(v___x_118_, 0, v_x_113_);
v___x_127_ = v___x_118_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_x_113_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_k_123_);
v___x_127_ = v_reuseFailAlloc_132_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_128_; lean_object* v___x_130_; 
v___x_128_ = l_Lean_Grind_CommRing_Mon_div(v_m_109_, v_m_108_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___x_128_);
lean_ctor_set(v___x_111_, 0, v___x_127_);
v___x_130_ = v___x_111_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v___x_128_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
else
{
lean_dec(v_k_123_);
lean_del_object(v___x_118_);
lean_dec(v_x_113_);
lean_del_object(v___x_111_);
v_x_104_ = v_m_109_;
v_x_105_ = v_m_108_;
goto _start;
}
}
}
else
{
lean_object* v___x_134_; lean_object* v___x_136_; 
lean_del_object(v___x_118_);
lean_dec(v_k_116_);
lean_dec(v_x_115_);
v___x_134_ = l_Lean_Grind_CommRing_Mon_div(v_m_109_, v_x_105_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___x_134_);
v___x_136_ = v___x_111_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v_p_106_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v___x_134_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
return v___x_136_;
}
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Mon_coprime(lean_object* v_x_141_, lean_object* v_x_142_){
_start:
{
if (lean_obj_tag(v_x_141_) == 0)
{
uint8_t v___x_143_; 
v___x_143_ = 1;
return v___x_143_;
}
else
{
if (lean_obj_tag(v_x_142_) == 0)
{
uint8_t v___x_144_; 
v___x_144_ = 1;
return v___x_144_;
}
else
{
lean_object* v_p_145_; lean_object* v_p_146_; lean_object* v_m_147_; lean_object* v_m_148_; lean_object* v_x_149_; lean_object* v_x_150_; uint8_t v___x_151_; 
v_p_145_ = lean_ctor_get(v_x_141_, 0);
v_p_146_ = lean_ctor_get(v_x_142_, 0);
v_m_147_ = lean_ctor_get(v_x_141_, 1);
v_m_148_ = lean_ctor_get(v_x_142_, 1);
v_x_149_ = lean_ctor_get(v_p_145_, 0);
v_x_150_ = lean_ctor_get(v_p_146_, 0);
v___x_151_ = lean_nat_dec_lt(v_x_149_, v_x_150_);
if (v___x_151_ == 0)
{
uint8_t v___x_152_; 
v___x_152_ = lean_nat_dec_eq(v_x_149_, v_x_150_);
if (v___x_152_ == 0)
{
v_x_142_ = v_m_148_;
goto _start;
}
else
{
return v___x_151_;
}
}
else
{
v_x_141_ = v_m_147_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_coprime___boxed(lean_object* v_x_155_, lean_object* v_x_156_){
_start:
{
uint8_t v_res_157_; lean_object* v_r_158_; 
v_res_157_ = l_Lean_Grind_CommRing_Mon_coprime(v_x_155_, v_x_156_);
lean_dec(v_x_156_);
lean_dec(v_x_155_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_x27(lean_object* v_p_159_, lean_object* v_k_160_, lean_object* v_char_x3f_161_){
_start:
{
if (lean_obj_tag(v_char_x3f_161_) == 0)
{
lean_object* v___x_162_; 
v___x_162_ = l_Lean_Grind_CommRing_Poly_mulConst(v_k_160_, v_p_159_);
return v___x_162_;
}
else
{
lean_object* v_val_163_; lean_object* v___x_164_; 
v_val_163_ = lean_ctor_get(v_char_x3f_161_, 0);
lean_inc(v_val_163_);
lean_dec_ref_known(v_char_x3f_161_, 1);
v___x_164_ = l_Lean_Grind_CommRing_Poly_mulConstC(v_k_160_, v_p_159_, v_val_163_);
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulConst_x27___boxed(lean_object* v_p_165_, lean_object* v_k_166_, lean_object* v_char_x3f_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Grind_CommRing_Poly_mulConst_x27(v_p_165_, v_k_166_, v_char_x3f_167_);
lean_dec(v_k_166_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_x27(lean_object* v_p_169_, lean_object* v_k_170_, lean_object* v_m_171_, lean_object* v_char_x3f_172_){
_start:
{
if (lean_obj_tag(v_char_x3f_172_) == 0)
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Grind_CommRing_Poly_mulMon(v_k_170_, v_m_171_, v_p_169_);
return v___x_173_;
}
else
{
lean_object* v_val_174_; lean_object* v___x_175_; 
v_val_174_ = lean_ctor_get(v_char_x3f_172_, 0);
lean_inc(v_val_174_);
lean_dec_ref_known(v_char_x3f_172_, 1);
v___x_175_ = l_Lean_Grind_CommRing_Poly_mulMonC(v_k_170_, v_m_171_, v_p_169_, v_val_174_);
return v___x_175_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_mulMon_x27___boxed(lean_object* v_p_176_, lean_object* v_k_177_, lean_object* v_m_178_, lean_object* v_char_x3f_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_Grind_CommRing_Poly_mulMon_x27(v_p_176_, v_k_177_, v_m_178_, v_char_x3f_179_);
lean_dec(v_k_177_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_combine_x27(lean_object* v_p_u2081_181_, lean_object* v_p_u2082_182_, lean_object* v_char_x3f_183_){
_start:
{
if (lean_obj_tag(v_char_x3f_183_) == 0)
{
lean_object* v___x_184_; 
v___x_184_ = l_Lean_Grind_CommRing_Poly_combine(v_p_u2081_181_, v_p_u2082_182_);
return v___x_184_;
}
else
{
lean_object* v_val_185_; lean_object* v___x_186_; 
v_val_185_ = lean_ctor_get(v_char_x3f_183_, 0);
lean_inc(v_val_185_);
lean_dec_ref_known(v_char_x3f_183_, 1);
v___x_186_ = l_Lean_Grind_CommRing_Poly_combineC(v_p_u2081_181_, v_p_u2082_182_, v_val_185_);
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_CommRing_Poly_spol_spec__0(lean_object* v_a_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_nat_to_int(v_a_187_);
return v___x_188_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spol___closed__0(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_unsigned_to_nat(0u);
v___x_190_ = lean_nat_to_int(v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spol___closed__1(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
return v___x_192_;
}
}
static lean_object* _init_l_Lean_Grind_CommRing_Poly_spol___closed__2(void){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_193_ = lean_box(0);
v___x_194_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_195_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__1, &l_Lean_Grind_CommRing_Poly_spol___closed__1_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__1);
v___x_196_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
lean_ctor_set(v___x_196_, 1, v___x_194_);
lean_ctor_set(v___x_196_, 2, v___x_193_);
lean_ctor_set(v___x_196_, 3, v___x_194_);
lean_ctor_set(v___x_196_, 4, v___x_193_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_spol(lean_object* v_p_u2081_197_, lean_object* v_p_u2082_198_, lean_object* v_char_x3f_199_){
_start:
{
if (lean_obj_tag(v_p_u2081_197_) == 0)
{
lean_dec_ref_known(v_p_u2081_197_, 1);
lean_dec(v_char_x3f_199_);
lean_dec_ref(v_p_u2082_198_);
goto v___jp_200_;
}
else
{
if (lean_obj_tag(v_p_u2082_198_) == 0)
{
lean_dec_ref_known(v_p_u2082_198_, 1);
lean_dec_ref_known(v_p_u2081_197_, 3);
lean_dec(v_char_x3f_199_);
goto v___jp_200_;
}
else
{
lean_object* v_k_202_; lean_object* v_v_203_; lean_object* v_p_204_; lean_object* v_k_205_; lean_object* v_v_206_; lean_object* v_p_207_; lean_object* v_m_208_; lean_object* v_m_u2081_209_; lean_object* v_m_u2082_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v_g_213_; lean_object* v___x_214_; lean_object* v_c_u2081_215_; lean_object* v___x_216_; lean_object* v_c_u2082_217_; lean_object* v_p_u2081_218_; lean_object* v_p_u2082_219_; lean_object* v_spol_220_; lean_object* v___x_221_; 
v_k_202_ = lean_ctor_get(v_p_u2081_197_, 0);
lean_inc(v_k_202_);
v_v_203_ = lean_ctor_get(v_p_u2081_197_, 1);
lean_inc_n(v_v_203_, 2);
v_p_204_ = lean_ctor_get(v_p_u2081_197_, 2);
lean_inc_ref(v_p_204_);
lean_dec_ref_known(v_p_u2081_197_, 3);
v_k_205_ = lean_ctor_get(v_p_u2082_198_, 0);
lean_inc(v_k_205_);
v_v_206_ = lean_ctor_get(v_p_u2082_198_, 1);
lean_inc_n(v_v_206_, 2);
v_p_207_ = lean_ctor_get(v_p_u2082_198_, 2);
lean_inc_ref(v_p_207_);
lean_dec_ref_known(v_p_u2082_198_, 3);
v_m_208_ = l_Lean_Grind_CommRing_Mon_lcm(v_v_203_, v_v_206_);
lean_inc(v_m_208_);
v_m_u2081_209_ = l_Lean_Grind_CommRing_Mon_div(v_m_208_, v_v_203_);
v_m_u2082_210_ = l_Lean_Grind_CommRing_Mon_div(v_m_208_, v_v_206_);
v___x_211_ = lean_nat_abs(v_k_202_);
v___x_212_ = lean_nat_abs(v_k_205_);
v_g_213_ = lean_nat_gcd(v___x_211_, v___x_212_);
lean_dec(v___x_212_);
lean_dec(v___x_211_);
v___x_214_ = lean_nat_to_int(v_g_213_);
v_c_u2081_215_ = lean_int_ediv(v_k_205_, v___x_214_);
lean_dec(v_k_205_);
v___x_216_ = lean_int_neg(v_k_202_);
lean_dec(v_k_202_);
v_c_u2082_217_ = lean_int_ediv(v___x_216_, v___x_214_);
lean_dec(v___x_214_);
lean_dec(v___x_216_);
lean_inc_n(v_char_x3f_199_, 2);
lean_inc(v_m_u2081_209_);
v_p_u2081_218_ = l_Lean_Grind_CommRing_Poly_mulMon_x27(v_p_204_, v_c_u2081_215_, v_m_u2081_209_, v_char_x3f_199_);
lean_inc(v_m_u2082_210_);
v_p_u2082_219_ = l_Lean_Grind_CommRing_Poly_mulMon_x27(v_p_207_, v_c_u2082_217_, v_m_u2082_210_, v_char_x3f_199_);
v_spol_220_ = l_Lean_Grind_CommRing_Poly_combine_x27(v_p_u2081_218_, v_p_u2082_219_, v_char_x3f_199_);
v___x_221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_221_, 0, v_spol_220_);
lean_ctor_set(v___x_221_, 1, v_c_u2081_215_);
lean_ctor_set(v___x_221_, 2, v_m_u2081_209_);
lean_ctor_set(v___x_221_, 3, v_c_u2082_217_);
lean_ctor_set(v___x_221_, 4, v_m_u2082_210_);
return v___x_221_;
}
}
v___jp_200_:
{
lean_object* v___x_201_; 
v___x_201_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__2, &l_Lean_Grind_CommRing_Poly_spol___closed__2_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__2);
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object* v_x_222_){
_start:
{
if (lean_obj_tag(v_x_222_) == 0)
{
lean_object* v___x_223_; 
v___x_223_ = lean_unsigned_to_nat(0u);
return v___x_223_;
}
else
{
lean_object* v_v_224_; lean_object* v___x_225_; 
v_v_224_ = lean_ctor_get(v_x_222_, 1);
v___x_225_ = l_Lean_Grind_CommRing_Mon_degree(v_v_224_);
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_degree___boxed(lean_object* v_x_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Lean_Grind_CommRing_Poly_degree(v_x_226_);
lean_dec_ref(v_x_226_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(lean_object* v_p_228_, lean_object* v_acc_229_){
_start:
{
if (lean_obj_tag(v_p_228_) == 0)
{
return v_acc_229_;
}
else
{
lean_object* v_p_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v_p_230_ = lean_ctor_get(v_p_228_, 2);
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_add(v_acc_229_, v___x_231_);
lean_dec(v_acc_229_);
v_p_228_ = v_p_230_;
v_acc_229_ = v___x_232_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go___boxed(lean_object* v_p_234_, lean_object* v_acc_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(v_p_234_, v_acc_235_);
lean_dec_ref(v_p_234_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_numTerms(lean_object* v_p_237_){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = l___private_Lean_Meta_Sym_Arith_Poly_0__Lean_Grind_CommRing_Poly_numTerms_go(v_p_237_, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_numTerms___boxed(lean_object* v_p_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_Grind_CommRing_Poly_numTerms(v_p_240_);
lean_dec_ref(v_p_240_);
return v_res_241_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_divides(lean_object* v_p_242_, lean_object* v_m_243_){
_start:
{
if (lean_obj_tag(v_p_242_) == 0)
{
uint8_t v___x_244_; 
v___x_244_ = 1;
return v___x_244_;
}
else
{
lean_object* v_v_245_; uint8_t v___x_246_; 
v_v_245_ = lean_ctor_get(v_p_242_, 1);
v___x_246_ = l_Lean_Grind_CommRing_Mon_divides(v_v_245_, v_m_243_);
return v___x_246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_divides___boxed(lean_object* v_p_247_, lean_object* v_m_248_){
_start:
{
uint8_t v_res_249_; lean_object* v_r_250_; 
v_res_249_ = l_Lean_Grind_CommRing_Poly_divides(v_p_247_, v_m_248_);
lean_dec(v_m_248_);
lean_dec_ref(v_p_247_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lc(lean_object* v_x_251_){
_start:
{
lean_object* v_k_252_; 
v_k_252_ = lean_ctor_get(v_x_251_, 0);
lean_inc(v_k_252_);
return v_k_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lc___boxed(lean_object* v_x_253_){
_start:
{
lean_object* v_res_254_; 
v_res_254_ = l_Lean_Grind_CommRing_Poly_lc(v_x_253_);
lean_dec_ref(v_x_253_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lm(lean_object* v_x_255_){
_start:
{
if (lean_obj_tag(v_x_255_) == 0)
{
lean_object* v___x_256_; 
v___x_256_ = lean_box(0);
return v___x_256_;
}
else
{
lean_object* v_v_257_; 
v_v_257_ = lean_ctor_get(v_x_255_, 1);
lean_inc(v_v_257_);
return v_v_257_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_lm___boxed(lean_object* v_x_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Grind_CommRing_Poly_lm(v_x_258_);
lean_dec_ref(v_x_258_);
return v_res_259_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_isZero(lean_object* v_x_260_){
_start:
{
if (lean_obj_tag(v_x_260_) == 0)
{
lean_object* v_k_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v_k_261_ = lean_ctor_get(v_x_260_, 0);
v___x_262_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_263_ = lean_int_dec_eq(v_k_261_, v___x_262_);
return v___x_263_;
}
else
{
uint8_t v___x_264_; 
v___x_264_ = 0;
return v___x_264_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_isZero___boxed(lean_object* v_x_265_){
_start:
{
uint8_t v_res_266_; lean_object* v_r_267_; 
v_res_266_ = l_Lean_Grind_CommRing_Poly_isZero(v_x_265_);
lean_dec_ref(v_x_265_);
v_r_267_ = lean_box(v_res_266_);
return v_r_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_getConst(lean_object* v_x_268_){
_start:
{
if (lean_obj_tag(v_x_268_) == 0)
{
lean_object* v_k_269_; 
v_k_269_ = lean_ctor_get(v_x_268_, 0);
lean_inc(v_k_269_);
return v_k_269_;
}
else
{
lean_object* v_p_270_; 
v_p_270_ = lean_ctor_get(v_x_268_, 2);
v_x_268_ = v_p_270_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_getConst___boxed(lean_object* v_x_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l_Lean_Grind_CommRing_Poly_getConst(v_x_272_);
lean_dec_ref(v_x_272_);
return v_res_273_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_checkCoeffs(lean_object* v_x_274_){
_start:
{
if (lean_obj_tag(v_x_274_) == 0)
{
uint8_t v___x_275_; 
v___x_275_ = 1;
return v___x_275_;
}
else
{
lean_object* v_k_276_; lean_object* v_p_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v_k_276_ = lean_ctor_get(v_x_274_, 0);
v_p_277_ = lean_ctor_get(v_x_274_, 2);
v___x_278_ = lean_obj_once(&l_Lean_Grind_CommRing_Poly_spol___closed__0, &l_Lean_Grind_CommRing_Poly_spol___closed__0_once, _init_l_Lean_Grind_CommRing_Poly_spol___closed__0);
v___x_279_ = lean_int_dec_eq(v_k_276_, v___x_278_);
if (v___x_279_ == 0)
{
v_x_274_ = v_p_277_;
goto _start;
}
else
{
uint8_t v___x_281_; 
v___x_281_ = 0;
return v___x_281_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_checkCoeffs___boxed(lean_object* v_x_282_){
_start:
{
uint8_t v_res_283_; lean_object* v_r_284_; 
v_res_283_ = l_Lean_Grind_CommRing_Poly_checkCoeffs(v_x_282_);
lean_dec_ref(v_x_282_);
v_r_284_ = lean_box(v_res_283_);
return v_r_284_;
}
}
LEAN_EXPORT uint8_t l_Lean_Grind_CommRing_Poly_checkNoUnitMon(lean_object* v_x_285_){
_start:
{
if (lean_obj_tag(v_x_285_) == 0)
{
uint8_t v___x_286_; 
v___x_286_ = 1;
return v___x_286_;
}
else
{
lean_object* v_v_287_; 
v_v_287_ = lean_ctor_get(v_x_285_, 1);
if (lean_obj_tag(v_v_287_) == 0)
{
uint8_t v___x_288_; 
v___x_288_ = 0;
return v___x_288_;
}
else
{
lean_object* v_p_289_; 
v_p_289_ = lean_ctor_get(v_x_285_, 2);
v_x_285_ = v_p_289_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_checkNoUnitMon___boxed(lean_object* v_x_291_){
_start:
{
uint8_t v_res_292_; lean_object* v_r_293_; 
v_res_292_ = l_Lean_Grind_CommRing_Poly_checkNoUnitMon(v_x_291_);
lean_dec_ref(v_x_291_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_size(lean_object* v_x_294_){
_start:
{
if (lean_obj_tag(v_x_294_) == 0)
{
lean_object* v___x_295_; 
v___x_295_ = lean_unsigned_to_nat(0u);
return v___x_295_;
}
else
{
lean_object* v_m_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v_m_296_ = lean_ctor_get(v_x_294_, 1);
v___x_297_ = l_Lean_Grind_CommRing_Mon_size(v_m_296_);
v___x_298_ = lean_unsigned_to_nat(1u);
v___x_299_ = lean_nat_add(v___x_297_, v___x_298_);
lean_dec(v___x_297_);
return v___x_299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Mon_size___boxed(lean_object* v_x_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_Grind_CommRing_Mon_size(v_x_300_);
lean_dec(v_x_300_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_size(lean_object* v_x_302_){
_start:
{
if (lean_obj_tag(v_x_302_) == 0)
{
lean_object* v___x_303_; 
v___x_303_ = lean_unsigned_to_nat(1u);
return v___x_303_;
}
else
{
lean_object* v_v_304_; lean_object* v_p_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v_v_304_ = lean_ctor_get(v_x_302_, 1);
v_p_305_ = lean_ctor_get(v_x_302_, 2);
v___x_306_ = l_Lean_Grind_CommRing_Mon_size(v_v_304_);
v___x_307_ = lean_unsigned_to_nat(1u);
v___x_308_ = lean_nat_add(v___x_306_, v___x_307_);
lean_dec(v___x_306_);
v___x_309_ = l_Lean_Grind_CommRing_Poly_size(v_p_305_);
v___x_310_ = lean_nat_add(v___x_308_, v___x_309_);
lean_dec(v___x_309_);
lean_dec(v___x_308_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_CommRing_Poly_size___boxed(lean_object* v_x_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l_Lean_Grind_CommRing_Poly_size(v_x_311_);
lean_dec_ref(v_x_311_);
return v_res_312_;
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
