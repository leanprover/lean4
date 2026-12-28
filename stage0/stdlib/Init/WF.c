// Lean compiler output
// Module: Init.WF
// Imports: public import Init.BinderNameHint public import Init.Grind.Tactics public import Init.Data.Prod.Lex import Init.Data.Nat.Basic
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Nat_recCompiled___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_wrap___redArg(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_wrap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_wrap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_wrap___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_empty___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_empty(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_wellFoundedRelation;
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodLex___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodLex___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodLex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_instWellFoundedRelation___redArg();
LEAN_EXPORT lean_object* l_Prod_instWellFoundedRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Prod_instWellFoundedRelation(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelLeft___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelLeft___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelLeft(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelRight___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelRight___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelRight(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_rprod___redArg();
LEAN_EXPORT lean_object* l_Prod_rprod___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Prod_rprod(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation___redArg();
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaRevLex___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaRevLex___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaRevLex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaSkipLeft___redArg();
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaSkipLeft___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaSkipLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_emptyWf___redArg();
LEAN_EXPORT lean_object* l_emptyWf___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_emptyWf(lean_object*);
LEAN_EXPORT lean_object* l_invImage___redArg();
LEAN_EXPORT lean_object* l_invImage___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_invImage(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_invImage___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_lt__wfRel;
LEAN_EXPORT lean_object* l_measure___redArg();
LEAN_EXPORT lean_object* l_measure___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_measure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_measure___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_sizeOfWFRel___redArg();
LEAN_EXPORT lean_object* l_sizeOfWFRel___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_sizeOfWFRel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_sizeOfWFRel___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Prod_lex___redArg();
LEAN_EXPORT lean_object* l_Prod_lex___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Prod_lex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_PSigma_lex___redArg();
LEAN_EXPORT lean_object* l_PSigma_lex___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_PSigma_lex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_PSigma_lex___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_PSigma_skipLeft___redArg();
LEAN_EXPORT lean_object* l_PSigma_skipLeft___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_PSigma_skipLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_eager(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_eager___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_Nat_fix_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_Nat_fix_go___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_Nat_fix_go___redArg___closed__0 = (const lean_object*)&l_WellFounded_Nat_fix_go___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_wfParam___redArg(lean_object*);
LEAN_EXPORT lean_object* l_wfParam___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_wfParam(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_wfParam___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_wrap___redArg(lean_object* v_x_1_){
_start:
{
lean_inc(v_x_1_);
return v_x_1_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_wrap___redArg___boxed(lean_object* v_x_2_){
_start:
{
lean_object* v_res_3_; 
v_res_3_ = l_WellFounded_wrap___redArg(v_x_2_);
lean_dec(v_x_2_);
return v_res_3_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_wrap(lean_object* v_00_u03b1_4_, lean_object* v_r_5_, lean_object* v_h_6_, lean_object* v_x_7_){
_start:
{
lean_inc(v_x_7_);
return v_x_7_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_wrap___boxed(lean_object* v_00_u03b1_8_, lean_object* v_r_9_, lean_object* v_h_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_WellFounded_wrap(v_00_u03b1_8_, v_r_9_, v_h_10_, v_x_11_);
lean_dec(v_x_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_empty___redArg(){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_box(0);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_empty___redArg___boxed(lean_object* v___dummy_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_WellFoundedRelation_empty___redArg();
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_empty(lean_object* v_00_u03b1_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = lean_box(0);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage___redArg(){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_box(0);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage___redArg___boxed(lean_object* v___dummy_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_WellFoundedRelation_invImage___redArg();
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage(lean_object* v_00_u03b1_23_, lean_object* v_00_u03b2_24_, lean_object* v_f_25_, lean_object* v_h_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = lean_box(0);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_invImage___boxed(lean_object* v_00_u03b1_28_, lean_object* v_00_u03b2_29_, lean_object* v_f_30_, lean_object* v_h_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_WellFoundedRelation_invImage(v_00_u03b1_28_, v_00_u03b2_29_, v_f_30_, v_h_31_);
lean_dec(v_f_30_);
return v_res_32_;
}
}
static lean_object* _init_l_Nat_wellFoundedRelation(void){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = lean_box(0);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure___redArg(){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = lean_box(0);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure___redArg___boxed(lean_object* v___dummy_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_WellFoundedRelation_measure___redArg();
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure(lean_object* v_00_u03b1_38_, lean_object* v_f_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_box(0);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_measure___boxed(lean_object* v_00_u03b1_41_, lean_object* v_f_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_WellFoundedRelation_measure(v_00_u03b1_41_, v_f_42_);
lean_dec_ref(v_f_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf___redArg(){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = lean_box(0);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf___redArg___boxed(lean_object* v___dummy_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l_WellFoundedRelation_sizeOf___redArg();
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf(lean_object* v_00_u03b1_48_, lean_object* v_inst_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lean_box(0);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_sizeOf___boxed(lean_object* v_00_u03b1_51_, lean_object* v_inst_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_WellFoundedRelation_sizeOf(v_00_u03b1_51_, v_inst_52_);
lean_dec_ref(v_inst_52_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodLex___redArg(){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_box(0);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodLex___redArg___boxed(lean_object* v___dummy_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l_WellFoundedRelation_prodLex___redArg();
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodLex(lean_object* v_00_u03b1_58_, lean_object* v_00_u03b2_59_, lean_object* v_ha_60_, lean_object* v_hb_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lean_box(0);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Prod_instWellFoundedRelation___redArg(){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = lean_box(0);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Prod_instWellFoundedRelation___redArg___boxed(lean_object* v___dummy_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Prod_instWellFoundedRelation___redArg();
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Prod_instWellFoundedRelation(lean_object* v_00_u03b1_67_, lean_object* v_00_u03b2_68_, lean_object* v_ha_69_, lean_object* v_hb_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = lean_box(0);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelLeft___redArg(){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelLeft___redArg___boxed(lean_object* v___dummy_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_WellFoundedRelation_prodRelLeft___redArg();
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelLeft(lean_object* v_00_u03b1_76_, lean_object* v_00_u03b2_77_, lean_object* v_ha_78_, lean_object* v_rb_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lean_box(0);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelRight___redArg(){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = lean_box(0);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelRight___redArg___boxed(lean_object* v___dummy_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_WellFoundedRelation_prodRelRight___redArg();
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_prodRelRight(lean_object* v_00_u03b1_85_, lean_object* v_00_u03b2_86_, lean_object* v_ra_87_, lean_object* v_hb_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lean_box(0);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Prod_rprod___redArg(){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = lean_box(0);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Prod_rprod___redArg___boxed(lean_object* v___dummy_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_Prod_rprod___redArg();
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Prod_rprod(lean_object* v_00_u03b1_94_, lean_object* v_00_u03b2_95_, lean_object* v_ha_96_, lean_object* v_hb_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = lean_box(0);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex___redArg(){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = lean_box(0);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex___redArg___boxed(lean_object* v___dummy_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_WellFoundedRelation_pSigmaLex___redArg();
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex(lean_object* v_00_u03b1_103_, lean_object* v_00_u03b2_104_, lean_object* v_ha_105_, lean_object* v_hb_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = lean_box(0);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaLex___boxed(lean_object* v_00_u03b1_108_, lean_object* v_00_u03b2_109_, lean_object* v_ha_110_, lean_object* v_hb_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_WellFoundedRelation_pSigmaLex(v_00_u03b1_108_, v_00_u03b2_109_, v_ha_110_, v_hb_111_);
lean_dec_ref(v_hb_111_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation___redArg(){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = lean_box(0);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation___redArg___boxed(lean_object* v___dummy_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_PSigma_instWellFoundedRelation___redArg();
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation(lean_object* v_00_u03b1_117_, lean_object* v_00_u03b2_118_, lean_object* v_ha_119_, lean_object* v_hb_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = lean_box(0);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_PSigma_instWellFoundedRelation___boxed(lean_object* v_00_u03b1_122_, lean_object* v_00_u03b2_123_, lean_object* v_ha_124_, lean_object* v_hb_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_PSigma_instWellFoundedRelation(v_00_u03b1_122_, v_00_u03b2_123_, v_ha_124_, v_hb_125_);
lean_dec_ref(v_hb_125_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaRevLex___redArg(){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = lean_box(0);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaRevLex___redArg___boxed(lean_object* v___dummy_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_WellFoundedRelation_pSigmaRevLex___redArg();
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaRevLex(lean_object* v_00_u03b1_131_, lean_object* v_00_u03b2_132_, lean_object* v_ha_133_, lean_object* v_hb_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_box(0);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaSkipLeft___redArg(){
_start:
{
lean_object* v___x_137_; 
v___x_137_ = lean_box(0);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaSkipLeft___redArg___boxed(lean_object* v___dummy_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_WellFoundedRelation_pSigmaSkipLeft___redArg();
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l_WellFoundedRelation_pSigmaSkipLeft(lean_object* v_00_u03b1_140_, lean_object* v_00_u03b2_141_, lean_object* v_hb_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = lean_box(0);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_emptyWf___redArg(){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = lean_box(0);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_emptyWf___redArg___boxed(lean_object* v___dummy_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_emptyWf___redArg();
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_emptyWf(lean_object* v___y_148_){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = lean_box(0);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_invImage___redArg(){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = lean_box(0);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_invImage___redArg___boxed(lean_object* v___dummy_152_){
_start:
{
lean_object* v_res_153_; 
v_res_153_ = l_invImage___redArg();
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_invImage(lean_object* v_00_u03b1_154_, lean_object* v_00_u03b2_155_, lean_object* v_f_156_, lean_object* v_h_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lean_box(0);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_invImage___boxed(lean_object* v_00_u03b1_159_, lean_object* v_00_u03b2_160_, lean_object* v_f_161_, lean_object* v_h_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_invImage(v_00_u03b1_159_, v_00_u03b2_160_, v_f_161_, v_h_162_);
lean_dec(v_f_161_);
return v_res_163_;
}
}
static lean_object* _init_l_Nat_lt__wfRel(void){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = lean_box(0);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l_measure___redArg(){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lean_box(0);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_measure___redArg___boxed(lean_object* v___dummy_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_measure___redArg();
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_measure(lean_object* v_00_u03b1_169_, lean_object* v_f_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = lean_box(0);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_measure___boxed(lean_object* v_00_u03b1_172_, lean_object* v_f_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l_measure(v_00_u03b1_172_, v_f_173_);
lean_dec_ref(v_f_173_);
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l_sizeOfWFRel___redArg(){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = lean_box(0);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_sizeOfWFRel___redArg___boxed(lean_object* v___dummy_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l_sizeOfWFRel___redArg();
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_sizeOfWFRel(lean_object* v_00_u03b1_179_, lean_object* v_inst_180_){
_start:
{
lean_object* v___x_181_; 
v___x_181_ = lean_box(0);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_sizeOfWFRel___boxed(lean_object* v_00_u03b1_182_, lean_object* v_inst_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_sizeOfWFRel(v_00_u03b1_182_, v_inst_183_);
lean_dec_ref(v_inst_183_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Prod_lex___redArg(){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = lean_box(0);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Prod_lex___redArg___boxed(lean_object* v___dummy_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Prod_lex___redArg();
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Prod_lex(lean_object* v_00_u03b1_189_, lean_object* v_00_u03b2_190_, lean_object* v_ha_191_, lean_object* v_hb_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = lean_box(0);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_PSigma_lex___redArg(){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = lean_box(0);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_PSigma_lex___redArg___boxed(lean_object* v___dummy_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_PSigma_lex___redArg();
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_PSigma_lex(lean_object* v_00_u03b1_198_, lean_object* v_00_u03b2_199_, lean_object* v_ha_200_, lean_object* v_hb_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = lean_box(0);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_PSigma_lex___boxed(lean_object* v_00_u03b1_203_, lean_object* v_00_u03b2_204_, lean_object* v_ha_205_, lean_object* v_hb_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_PSigma_lex(v_00_u03b1_203_, v_00_u03b2_204_, v_ha_205_, v_hb_206_);
lean_dec_ref(v_hb_206_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_PSigma_skipLeft___redArg(){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = lean_box(0);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_PSigma_skipLeft___redArg___boxed(lean_object* v___dummy_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_PSigma_skipLeft___redArg();
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_PSigma_skipLeft(lean_object* v_00_u03b1_212_, lean_object* v_00_u03b2_213_, lean_object* v_hb_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = lean_box(0);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_eager(lean_object* v_n_216_){
_start:
{
lean_inc(v_n_216_);
return v_n_216_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_eager___boxed(lean_object* v_n_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_WellFounded_Nat_eager(v_n_217_);
lean_dec(v_n_217_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__0(lean_object* v_x_219_, lean_object* v_hfuel_220_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__0___boxed(lean_object* v_x_221_, lean_object* v_hfuel_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l_WellFounded_Nat_fix_go___redArg___lam__0(v_x_221_, v_hfuel_222_);
lean_dec(v_x_221_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__1(lean_object* v_ih_224_, lean_object* v_y_225_, lean_object* v_hy_226_){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = lean_apply_2(v_ih_224_, v_y_225_, lean_box(0));
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__2(lean_object* v_F_228_, lean_object* v_x_229_, lean_object* v_ih_230_, lean_object* v_x_231_, lean_object* v_hfuel_232_){
_start:
{
lean_object* v___f_233_; lean_object* v___x_234_; 
v___f_233_ = lean_alloc_closure((void*)(l_WellFounded_Nat_fix_go___redArg___lam__1), 3, 1);
lean_closure_set(v___f_233_, 0, v_ih_230_);
v___x_234_ = lean_apply_2(v_F_228_, v_x_231_, v___f_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___lam__2___boxed(lean_object* v_F_235_, lean_object* v_x_236_, lean_object* v_ih_237_, lean_object* v_x_238_, lean_object* v_hfuel_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_WellFounded_Nat_fix_go___redArg___lam__2(v_F_235_, v_x_236_, v_ih_237_, v_x_238_, v_hfuel_239_);
lean_dec(v_x_236_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg(lean_object* v_F_242_, lean_object* v_fuel_243_, lean_object* v_x_244_){
_start:
{
lean_object* v___f_245_; lean_object* v___f_246_; lean_object* v___x_13__overap_247_; lean_object* v___x_248_; 
v___f_245_ = ((lean_object*)(l_WellFounded_Nat_fix_go___redArg___closed__0));
v___f_246_ = lean_alloc_closure((void*)(l_WellFounded_Nat_fix_go___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_246_, 0, v_F_242_);
v___x_13__overap_247_ = l_Nat_recCompiled___redArg(v___f_245_, v___f_246_, v_fuel_243_);
v___x_248_ = lean_apply_2(v___x_13__overap_247_, v_x_244_, lean_box(0));
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___redArg___boxed(lean_object* v_F_249_, lean_object* v_fuel_250_, lean_object* v_x_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_WellFounded_Nat_fix_go___redArg(v_F_249_, v_fuel_250_, v_x_251_);
lean_dec(v_fuel_250_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go(lean_object* v_00_u03b1_253_, lean_object* v_motive_254_, lean_object* v_h_255_, lean_object* v_F_256_, lean_object* v_fuel_257_, lean_object* v_x_258_, lean_object* v_a_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_WellFounded_Nat_fix_go___redArg(v_F_256_, v_fuel_257_, v_x_258_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix_go___boxed(lean_object* v_00_u03b1_261_, lean_object* v_motive_262_, lean_object* v_h_263_, lean_object* v_F_264_, lean_object* v_fuel_265_, lean_object* v_x_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_WellFounded_Nat_fix_go(v_00_u03b1_261_, v_motive_262_, v_h_263_, v_F_264_, v_fuel_265_, v_x_266_, v_a_267_);
lean_dec(v_fuel_265_);
lean_dec_ref(v_h_263_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__0(lean_object* v_h_269_, lean_object* v_F_270_, lean_object* v_x_271_){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
lean_inc(v_x_271_);
v___x_272_ = lean_apply_1(v_h_269_, v_x_271_);
v___x_273_ = lean_unsigned_to_nat(1u);
v___x_274_ = lean_nat_add(v___x_272_, v___x_273_);
lean_dec(v___x_272_);
v___x_275_ = l_WellFounded_Nat_fix_go___redArg(v_F_270_, v___x_274_, v_x_271_);
lean_dec(v___x_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__1(lean_object* v_ih_276_, lean_object* v_y_277_, lean_object* v_x_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = lean_apply_1(v_ih_276_, v_y_277_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__2(lean_object* v_F_280_, lean_object* v_x_281_, lean_object* v_ih_282_, lean_object* v_x_283_){
_start:
{
lean_object* v___f_284_; lean_object* v___x_285_; 
v___f_284_ = lean_alloc_closure((void*)(l_WellFounded_Nat_fix___redArg___lam__1), 3, 1);
lean_closure_set(v___f_284_, 0, v_ih_282_);
v___x_285_ = lean_apply_2(v_F_280_, v_x_283_, v___f_284_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg___lam__2___boxed(lean_object* v_F_286_, lean_object* v_x_287_, lean_object* v_ih_288_, lean_object* v_x_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_WellFounded_Nat_fix___redArg___lam__2(v_F_286_, v_x_287_, v_ih_288_, v_x_289_);
lean_dec(v_x_287_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix___redArg(lean_object* v_h_291_, lean_object* v_F_292_, lean_object* v_x_293_){
_start:
{
lean_object* v___f_294_; lean_object* v___f_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_48__overap_299_; lean_object* v___x_300_; 
lean_inc(v_F_292_);
lean_inc_ref(v_h_291_);
v___f_294_ = lean_alloc_closure((void*)(l_WellFounded_Nat_fix___redArg___lam__0), 3, 2);
lean_closure_set(v___f_294_, 0, v_h_291_);
lean_closure_set(v___f_294_, 1, v_F_292_);
v___f_295_ = lean_alloc_closure((void*)(l_WellFounded_Nat_fix___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_295_, 0, v_F_292_);
lean_inc(v_x_293_);
v___x_296_ = lean_apply_1(v_h_291_, v_x_293_);
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v___x_296_, v___x_297_);
lean_dec(v___x_296_);
v___x_48__overap_299_ = l_Nat_recCompiled___redArg(v___f_294_, v___f_295_, v___x_298_);
lean_dec(v___x_298_);
lean_dec_ref(v___f_294_);
v___x_300_ = lean_apply_1(v___x_48__overap_299_, v_x_293_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_Nat_fix(lean_object* v_00_u03b1_301_, lean_object* v_motive_302_, lean_object* v_h_303_, lean_object* v_F_304_, lean_object* v_x_305_){
_start:
{
lean_object* v___x_306_; 
v___x_306_ = l_WellFounded_Nat_fix___redArg(v_h_303_, v_F_304_, v_x_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_wfParam___redArg(lean_object* v_a_307_){
_start:
{
lean_inc(v_a_307_);
return v_a_307_;
}
}
LEAN_EXPORT lean_object* l_wfParam___redArg___boxed(lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_wfParam___redArg(v_a_308_);
lean_dec(v_a_308_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_wfParam(lean_object* v_00_u03b1_310_, lean_object* v_a_311_){
_start:
{
lean_inc(v_a_311_);
return v_a_311_;
}
}
LEAN_EXPORT lean_object* l_wfParam___boxed(lean_object* v_00_u03b1_312_, lean_object* v_a_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_wfParam(v_00_u03b1_312_, v_a_313_);
lean_dec(v_a_313_);
return v_res_314_;
}
}
lean_object* runtime_initialize_Init_BinderNameHint(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Tactics(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Prod_Lex(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_WF(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_BinderNameHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Prod_Lex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Nat_wellFoundedRelation = _init_l_Nat_wellFoundedRelation();
lean_mark_persistent(l_Nat_wellFoundedRelation);
l_Nat_lt__wfRel = _init_l_Nat_lt__wfRel();
lean_mark_persistent(l_Nat_lt__wfRel);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_WF(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_BinderNameHint(uint8_t builtin);
lean_object* initialize_Init_Grind_Tactics(uint8_t builtin);
lean_object* initialize_Init_Data_Prod_Lex(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_WF(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_BinderNameHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Prod_Lex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_WF(builtin);
}
#ifdef __cplusplus
}
#endif
