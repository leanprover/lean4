// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.CtorIdx
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Constructions.CtorIdx import Lean.Meta.CtorIdxHInj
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
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
struct lean_results_1 l_Lean_executeReservedNameAction(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
struct lean_results_1 l_Lean_isCtorIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateCtorIdxUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.Tactic.Grind.CtorIdx"};
static const lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateCtorIdxUp___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateCtorIdxUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.Grind.propagateCtorIdxUp"};
static const lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateCtorIdxUp___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_propagateCtorIdxUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 162, .m_capacity = 162, .m_length = 161, .m_data = "assertion violation: aType.isAppOfArity indInfo.name (indInfo.numParams + indInfo.numIndices)\n      -- both types should be headed by the same type former\n      "};
static const lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateCtorIdxUp___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCtorIdxUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_48772__overap_15_; lean_object* v___x_16_; 
v___x_14_ = lean_obj_once(&l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0, &l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0);
v___x_48772__overap_15_ = lean_panic_fn_borrowed(v___x_14_, v_msg_2_);
lean_inc(v___y_12_);
lean_inc_ref(v___y_11_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc(v___y_3_);
v___x_16_ = lean_apply_11(v___x_48772__overap_15_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_16_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_16_);
lean_dec_ref(v___x_16_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___boxed(lean_object* v_msg_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(v_msg_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec(v___y_18_);
return v_res_29_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_35_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__3));
v___x_36_ = lean_unsigned_to_nat(6u);
v___x_37_ = lean_unsigned_to_nat(37u);
v___x_38_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__2));
v___x_39_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__1));
v___x_40_ = l_mkPanicMessageWithDecl(v___x_39_, v___x_38_, v___x_37_, v___x_36_, v___x_35_);
return v___x_40_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCtorIdxUp(lean_object* v_e_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v___y_54_; lean_object* v___y_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___y_58_; lean_object* v___y_59_; lean_object* v___y_60_; lean_object* v___y_61_; lean_object* v___y_62_; lean_object* v___y_63_; lean_object* v___y_64_; lean_object* v___y_65_; lean_object* v___y_66_; lean_object* v___y_91_; lean_object* v___y_92_; lean_object* v___y_93_; lean_object* v___y_94_; lean_object* v___y_95_; lean_object* v___y_96_; lean_object* v___y_97_; lean_object* v___y_98_; lean_object* v___y_99_; lean_object* v___y_100_; lean_object* v___y_101_; lean_object* v___y_122_; lean_object* v___y_123_; lean_object* v___y_124_; lean_object* v___y_125_; lean_object* v___y_126_; lean_object* v___y_127_; lean_object* v___y_128_; lean_object* v___y_129_; lean_object* v___y_130_; lean_object* v___y_131_; lean_object* v___y_132_; lean_object* v___y_133_; lean_object* v___y_134_; lean_object* v___y_142_; lean_object* v___y_143_; lean_object* v___y_144_; lean_object* v___y_145_; lean_object* v___y_146_; lean_object* v___y_147_; lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_161_; lean_object* v___y_162_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; lean_object* v___y_167_; lean_object* v___y_168_; lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v___y_172_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___x_206_; lean_object* v_f_208_; lean_object* v_xs_209_; lean_object* v___y_210_; lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v___y_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_206_ = l_Lean_instInhabitedExpr;
v___x_268_ = l_Lean_Expr_getAppFn(v_e_41_);
v___x_269_ = l_Lean_Expr_isApp(v_e_41_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; 
v___x_270_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0));
v_f_208_ = v___x_268_;
v_xs_209_ = v___x_270_;
v___y_210_ = v_a_42_;
v___y_211_ = v_a_43_;
v___y_212_ = v_a_44_;
v___y_213_ = v_a_45_;
v___y_214_ = v_a_46_;
v___y_215_ = v_a_47_;
v___y_216_ = v_a_48_;
v___y_217_ = v_a_49_;
v___y_218_ = v_a_50_;
v___y_219_ = v_a_51_;
goto v___jp_207_;
}
else
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = l_Lean_Expr_getAppNumArgs(v_e_41_);
v___x_272_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_271_, v_e_41_);
lean_dec(v___x_271_);
v_f_208_ = v___x_268_;
v_xs_209_ = v___x_272_;
v___y_210_ = v_a_42_;
v___y_211_ = v_a_43_;
v___y_212_ = v_a_44_;
v___y_213_ = v_a_45_;
v___y_214_ = v_a_46_;
v___y_215_ = v_a_47_;
v___y_216_ = v_a_48_;
v___y_217_ = v_a_49_;
v___y_218_ = v_a_50_;
v___y_219_ = v_a_51_;
goto v___jp_207_;
}
v___jp_53_:
{
lean_object* v_cidx_67_; lean_object* v___x_68_; lean_object* v___y_69_; uint8_t v___y_70_; 
v_cidx_67_ = lean_ctor_get(v___y_55_, 2);
lean_inc(v_cidx_67_);
lean_dec_ref(v___y_55_);
v___x_68_ = l_Lean_mkNatLit(v_cidx_67_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_68_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
v___y_69_ = _res.v0;
v___y_70_ = _res.v1;
}
if (v___y_70_ == 0)
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_71_ = lean_unsigned_to_nat(0u);
v___x_72_ = lean_box(0);
lean_inc(v___y_69_);
v___x_73_ = lean_grind_internalize(v___y_69_, v___x_71_, v___x_72_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_73_) == 0)
{
lean_object* v___x_74_; 
lean_dec_ref_known(v___x_73_, 1);
v___x_74_ = lean_grind_mk_eq_proof(v___y_56_, v___y_54_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_74_) == 0)
{
lean_object* v_a_75_; lean_object* v___x_76_; lean_object* v___y_77_; uint8_t v___y_78_; 
v_a_75_ = lean_ctor_get(v___x_74_, 0);
lean_inc(v_a_75_);
lean_dec_ref_known(v___x_74_, 1);
v___x_76_ = l_Lean_Expr_appFn_x21(v_e_41_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___x_76_, v_a_75_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
lean_object* v___y_79_; uint8_t v___y_80_; 
lean_inc(v___y_69_);
lean_inc_ref(v_e_41_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_e_41_, v___y_69_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_81_ = l_Lean_Meta_mkExpectedPropHint(v___y_77_, v___y_79_);
v___x_82_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_41_, v___y_69_, v___x_81_, v___x_82_, v___y_57_, v___y_59_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
}
else
{
uint8_t v_tag_85_; 
lean_dec(v___y_77_);
lean_dec(v___y_69_);
lean_dec_ref(v_e_41_);
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_79_, v_tag_85_};
return _res;
}
}
else
{
uint8_t v_tag_86_; 
lean_dec(v___y_69_);
lean_dec_ref(v_e_41_);
v_tag_86_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_86_};
return _res;
}
}
else
{
lean_object* v_a_87_; uint8_t v_tag_88_; 
lean_dec(v___y_69_);
lean_dec_ref(v_e_41_);
v_a_87_ = lean_ctor_get(v___x_74_, 0);
lean_inc(v_a_87_);
lean_dec_ref_known(v___x_74_, 1);
v_tag_88_ = 1;
struct lean_results_1 _res = {v_a_87_, v_tag_88_};
return _res;
}
}
else
{
lean_dec(v___y_69_);
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v_e_41_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_73_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_73_);
lean_dec_ref(v___x_73_);
return _res;
}
}
else
{
uint8_t v_tag_89_; 
lean_dec_ref(v___y_56_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v_e_41_);
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_69_, v_tag_89_};
return _res;
}
}
v___jp_90_:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_102_ = l_Lean_mkAppN(v___y_99_, v___y_101_);
lean_dec_ref(v___y_101_);
v___x_103_ = l_Lean_Expr_app___override(v___x_102_, v___y_93_);
lean_inc_ref(v___x_103_);
v___x_104_ = lean_infer_type(v___x_103_, v___y_91_, v___y_95_, v___y_92_, v___y_97_);
if (lean_ptr_tag(v___x_104_) == 0)
{
lean_object* v_a_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_118_; 
v_a_105_ = lean_ctor_get(v___x_104_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v___x_104_);
if (v_isSharedCheck_118_ == 0)
{
v___x_107_ = v___x_104_;
v_isShared_108_ = v_isSharedCheck_118_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_a_105_);
lean_dec(v___x_104_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_118_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_110_; 
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 0, v___y_98_);
v___x_110_ = v___x_107_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v___y_98_);
v___x_110_ = v_reuseFailAlloc_117_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___y_113_; uint8_t v___y_114_; 
v___x_111_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
v___x_112_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewRawFact___redArg(v___x_103_, v_a_105_, v___y_100_, v___x_111_, v___x_112_, v___y_94_, v___y_96_, v___y_91_, v___y_95_, v___y_92_, v___y_97_);
v___y_113_ = _res.v0;
v___y_114_ = _res.v1;
}
if (v___y_114_ == 0)
{
lean_object* v___x_115_; uint8_t v_tag_116_; 
lean_dec(v___y_113_);
v___x_115_ = lean_box(0);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_115_, v_tag_116_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_113_, v___y_114_};
return _res;
}
}
}
}
else
{
lean_object* v_a_119_; uint8_t v_tag_120_; 
lean_dec_ref(v___x_103_);
lean_dec(v___y_100_);
lean_dec(v___y_98_);
v_a_119_ = lean_ctor_get(v___x_104_, 0);
lean_inc(v_a_119_);
lean_dec_ref_known(v___x_104_, 1);
v_tag_120_ = 1;
struct lean_results_1 _res = {v_a_119_, v_tag_120_};
return _res;
}
}
v___jp_121_:
{
lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_135_ = l_Lean_mkAppN(v___y_123_, v___y_134_);
lean_dec_ref(v___y_134_);
v___x_136_ = l_Lean_Expr_app___override(v___x_135_, v___y_126_);
v___x_137_ = l_Lean_Expr_isApp(v___y_133_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; 
lean_dec_ref(v___y_133_);
v___x_138_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0));
v___y_91_ = v___y_128_;
v___y_92_ = v___y_129_;
v___y_93_ = v___y_122_;
v___y_94_ = v___y_130_;
v___y_95_ = v___y_124_;
v___y_96_ = v___y_131_;
v___y_97_ = v___y_125_;
v___y_98_ = v___y_127_;
v___y_99_ = v___x_136_;
v___y_100_ = v___y_132_;
v___y_101_ = v___x_138_;
goto v___jp_90_;
}
else
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = l_Lean_Expr_getAppNumArgs(v___y_133_);
v___x_140_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_139_, v___y_133_);
lean_dec_ref(v___y_133_);
lean_dec(v___x_139_);
v___y_91_ = v___y_128_;
v___y_92_ = v___y_129_;
v___y_93_ = v___y_122_;
v___y_94_ = v___y_130_;
v___y_95_ = v___y_124_;
v___y_96_ = v___y_131_;
v___y_97_ = v___y_125_;
v___y_98_ = v___y_127_;
v___y_99_ = v___x_136_;
v___y_100_ = v___y_132_;
v___y_101_ = v___x_140_;
goto v___jp_90_;
}
}
v___jp_141_:
{
lean_object* v___x_155_; uint8_t v___x_156_; 
lean_inc(v___y_146_);
v___x_155_ = l_Lean_mkConst(v___y_146_, v___y_145_);
v___x_156_ = l_Lean_Expr_isApp(v___y_143_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; 
lean_dec_ref(v___y_143_);
v___x_157_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0));
v___y_122_ = v___y_142_;
v___y_123_ = v___x_155_;
v___y_124_ = v___y_152_;
v___y_125_ = v___y_154_;
v___y_126_ = v___y_144_;
v___y_127_ = v___y_146_;
v___y_128_ = v___y_151_;
v___y_129_ = v___y_153_;
v___y_130_ = v___y_149_;
v___y_131_ = v___y_150_;
v___y_132_ = v___y_148_;
v___y_133_ = v___y_147_;
v___y_134_ = v___x_157_;
goto v___jp_121_;
}
else
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = l_Lean_Expr_getAppNumArgs(v___y_143_);
v___x_159_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_158_, v___y_143_);
lean_dec_ref(v___y_143_);
lean_dec(v___x_158_);
v___y_122_ = v___y_142_;
v___y_123_ = v___x_155_;
v___y_124_ = v___y_152_;
v___y_125_ = v___y_154_;
v___y_126_ = v___y_144_;
v___y_127_ = v___y_146_;
v___y_128_ = v___y_151_;
v___y_129_ = v___y_153_;
v___y_130_ = v___y_149_;
v___y_131_ = v___y_150_;
v___y_132_ = v___y_148_;
v___y_133_ = v___y_147_;
v___y_134_ = v___x_159_;
goto v___jp_121_;
}
}
v___jp_160_:
{
lean_object* v___x_176_; 
lean_inc_ref(v___y_165_);
v___x_176_ = lean_infer_type(v___y_165_, v___y_164_, v___y_168_, v___y_174_, v___y_170_);
if (lean_ptr_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; lean_object* v___y_178_; uint8_t v___y_179_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_176_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_177_, v___y_164_, v___y_168_, v___y_174_, v___y_170_);
v___y_178_ = _res.v0;
v___y_179_ = _res.v1;
}
if (v___y_179_ == 0)
{
lean_object* v___x_180_; 
lean_inc_ref(v___y_162_);
v___x_180_ = lean_infer_type(v___y_162_, v___y_164_, v___y_168_, v___y_174_, v___y_170_);
if (lean_ptr_tag(v___x_180_) == 0)
{
lean_object* v_a_181_; lean_object* v___y_182_; uint8_t v___y_183_; 
v_a_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_a_181_);
lean_dec_ref_known(v___x_180_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_181_, v___y_164_, v___y_168_, v___y_174_, v___y_170_);
v___y_182_ = _res.v0;
v___y_183_ = _res.v1;
}
if (v___y_183_ == 0)
{
lean_object* v_name_184_; uint8_t v___x_185_; 
v_name_184_ = lean_ctor_get(v___y_171_, 0);
lean_inc(v_name_184_);
lean_dec_ref(v___y_171_);
lean_inc(v___y_167_);
v___x_185_ = l_Lean_Expr_isAppOfArity(v___y_178_, v_name_184_, v___y_167_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; 
lean_dec(v_name_184_);
lean_dec(v___y_182_);
lean_dec(v___y_178_);
lean_dec(v___y_175_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
v___x_186_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4, &l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4);
return l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(v___x_186_, v___y_172_, v___y_173_, v___y_163_, v___y_166_, v___y_169_, v___y_161_, v___y_164_, v___y_168_, v___y_174_, v___y_170_);
}
else
{
uint8_t v___x_189_; 
v___x_189_ = l_Lean_Expr_isAppOfArity(v___y_182_, v_name_184_, v___y_167_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; uint8_t v_tag_191_; 
lean_dec(v_name_184_);
lean_dec(v___y_182_);
lean_dec(v___y_178_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
v___x_190_ = lean_box(0);
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
else
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v_env_196_; uint8_t v___x_197_; 
v___x_192_ = l_Lean_Expr_getAppFn(v___y_178_);
v___x_193_ = l_Lean_Expr_constLevels_x21(v___x_192_);
lean_dec_ref(v___x_192_);
v___x_194_ = l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(v_name_184_);
v___x_195_ = lean_st_ref_get(v___y_170_);
v_env_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_env_196_);
lean_dec(v___x_195_);
v___x_197_ = l_Lean_Environment_containsOnBranch(v_env_196_, v___x_194_);
lean_dec_ref(v_env_196_);
if (v___x_197_ == 0)
{
lean_object* v___y_198_; uint8_t v___y_199_; 
lean_inc(v___x_194_);
{
struct lean_results_1 _res = l_Lean_executeReservedNameAction(v___x_194_, v___y_174_, v___y_170_);
v___y_198_ = _res.v0;
v___y_199_ = _res.v1;
}
if (v___y_199_ == 0)
{
lean_dec(v___y_198_);
v___y_142_ = v___y_162_;
v___y_143_ = v___y_178_;
v___y_144_ = v___y_165_;
v___y_145_ = v___x_193_;
v___y_146_ = v___x_194_;
v___y_147_ = v___y_182_;
v___y_148_ = v___y_175_;
v___y_149_ = v___y_172_;
v___y_150_ = v___y_163_;
v___y_151_ = v___y_164_;
v___y_152_ = v___y_168_;
v___y_153_ = v___y_174_;
v___y_154_ = v___y_170_;
goto v___jp_141_;
}
else
{
lean_dec(v___x_194_);
lean_dec(v___x_193_);
lean_dec(v___y_182_);
lean_dec(v___y_178_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
struct lean_results_1 _res = {v___y_198_, v___y_199_};
return _res;
}
}
else
{
v___y_142_ = v___y_162_;
v___y_143_ = v___y_178_;
v___y_144_ = v___y_165_;
v___y_145_ = v___x_193_;
v___y_146_ = v___x_194_;
v___y_147_ = v___y_182_;
v___y_148_ = v___y_175_;
v___y_149_ = v___y_172_;
v___y_150_ = v___y_163_;
v___y_151_ = v___y_164_;
v___y_152_ = v___y_168_;
v___y_153_ = v___y_174_;
v___y_154_ = v___y_170_;
goto v___jp_141_;
}
}
}
}
else
{
uint8_t v_tag_200_; 
lean_dec(v___y_178_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_182_, v_tag_200_};
return _res;
}
}
else
{
lean_object* v_a_201_; uint8_t v_tag_202_; 
lean_dec(v___y_178_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
v_a_201_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_a_201_);
lean_dec_ref_known(v___x_180_, 1);
v_tag_202_ = 1;
struct lean_results_1 _res = {v_a_201_, v_tag_202_};
return _res;
}
}
else
{
uint8_t v_tag_203_; 
lean_dec(v___y_175_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___y_178_, v_tag_203_};
return _res;
}
}
else
{
lean_object* v_a_204_; uint8_t v_tag_205_; 
lean_dec(v___y_175_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_165_);
lean_dec_ref(v___y_162_);
v_a_204_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_204_);
lean_dec_ref_known(v___x_176_, 1);
v_tag_205_ = 1;
struct lean_results_1 _res = {v_a_204_, v_tag_205_};
return _res;
}
}
v___jp_207_:
{
lean_object* v___x_220_; 
v___x_220_ = l_Lean_Expr_constName_x3f(v_f_208_);
lean_dec_ref(v_f_208_);
if (lean_obj_tag(v___x_220_) == 1)
{
lean_object* v_val_221_; lean_object* v___y_222_; uint8_t v___y_223_; 
v_val_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v___x_220_, 1);
{
struct lean_results_1 _res = l_Lean_isCtorIdx_x3f___redArg(v_val_221_, v___y_219_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
lean_dec(v_val_221_);
if (v___y_223_ == 0)
{
if (lean_obj_tag(v___y_222_) == 1)
{
lean_object* v_val_224_; lean_object* v_toConstantVal_225_; lean_object* v_numParams_226_; lean_object* v_numIndices_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v_val_224_ = lean_ctor_get(v___y_222_, 0);
lean_inc(v_val_224_);
lean_dec_ref_known(v___y_222_, 1);
v_toConstantVal_225_ = lean_ctor_get(v_val_224_, 0);
lean_inc_ref(v_toConstantVal_225_);
v_numParams_226_ = lean_ctor_get(v_val_224_, 1);
lean_inc(v_numParams_226_);
v_numIndices_227_ = lean_ctor_get(v_val_224_, 2);
lean_inc(v_numIndices_227_);
lean_dec(v_val_224_);
v___x_228_ = lean_array_get_size(v_xs_209_);
v___x_229_ = lean_nat_add(v_numParams_226_, v_numIndices_227_);
lean_dec(v_numIndices_227_);
lean_dec(v_numParams_226_);
v___x_230_ = lean_unsigned_to_nat(1u);
v___x_231_ = lean_nat_add(v___x_229_, v___x_230_);
v___x_232_ = lean_nat_dec_eq(v___x_228_, v___x_231_);
lean_dec(v___x_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
lean_dec_ref(v_xs_209_);
lean_dec_ref(v_e_41_);
v___x_233_ = lean_box(0);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
else
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___y_237_; uint8_t v___y_238_; 
v___x_235_ = lean_nat_sub(v___x_228_, v___x_230_);
v___x_236_ = lean_array_get(v___x_206_, v_xs_209_, v___x_235_);
lean_dec(v___x_235_);
lean_dec_ref(v_xs_209_);
lean_inc(v___x_236_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v___x_236_, v___y_210_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
uint8_t v_ctor_239_; 
v_ctor_239_ = lean_ctor_get_uint8(v___y_237_, sizeof(void*)*12 + 2);
if (v_ctor_239_ == 0)
{
lean_object* v___x_240_; uint8_t v_tag_241_; 
lean_dec(v___y_237_);
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
lean_dec_ref(v_e_41_);
v___x_240_ = lean_box(0);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
else
{
lean_object* v_self_242_; uint8_t v_heqProofs_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v_self_242_ = lean_ctor_get(v___y_237_, 0);
lean_inc_ref_n(v_self_242_, 2);
v_heqProofs_243_ = lean_ctor_get_uint8(v___y_237_, sizeof(void*)*12 + 4);
lean_dec(v___y_237_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_self_242_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
if (lean_obj_tag(v___y_244_) == 1)
{
if (v_heqProofs_243_ == 0)
{
lean_object* v_val_246_; 
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
v_val_246_ = lean_ctor_get(v___y_244_, 0);
lean_inc(v_val_246_);
lean_dec_ref_known(v___y_244_, 1);
v___y_54_ = v_self_242_;
v___y_55_ = v_val_246_;
v___y_56_ = v___x_236_;
v___y_57_ = v___y_210_;
v___y_58_ = v___y_211_;
v___y_59_ = v___y_212_;
v___y_60_ = v___y_213_;
v___y_61_ = v___y_214_;
v___y_62_ = v___y_215_;
v___y_63_ = v___y_216_;
v___y_64_ = v___y_217_;
v___y_65_ = v___y_218_;
v___y_66_ = v___y_219_;
goto v___jp_53_;
}
else
{
lean_object* v_val_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
v_val_247_ = lean_ctor_get(v___y_244_, 0);
lean_inc(v_val_247_);
lean_dec_ref_known(v___y_244_, 1);
lean_inc_ref(v_self_242_);
lean_inc(v___x_236_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v___x_236_, v_self_242_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
uint8_t v___x_250_; 
v___x_250_ = lean_unbox(v___y_248_);
lean_dec(v___y_248_);
if (v___x_250_ == 0)
{
lean_object* v___y_251_; uint8_t v___y_252_; 
lean_dec(v_val_247_);
lean_dec_ref(v_e_41_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v___x_236_, v___y_210_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
lean_object* v___y_253_; uint8_t v___y_254_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_self_242_, v___y_210_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
uint8_t v___x_255_; 
v___x_255_ = lean_nat_dec_le(v___y_251_, v___y_253_);
if (v___x_255_ == 0)
{
lean_dec(v___y_253_);
v___y_161_ = v___y_215_;
v___y_162_ = v_self_242_;
v___y_163_ = v___y_212_;
v___y_164_ = v___y_216_;
v___y_165_ = v___x_236_;
v___y_166_ = v___y_213_;
v___y_167_ = v___x_229_;
v___y_168_ = v___y_217_;
v___y_169_ = v___y_214_;
v___y_170_ = v___y_219_;
v___y_171_ = v_toConstantVal_225_;
v___y_172_ = v___y_210_;
v___y_173_ = v___y_211_;
v___y_174_ = v___y_218_;
v___y_175_ = v___y_251_;
goto v___jp_160_;
}
else
{
lean_dec(v___y_251_);
v___y_161_ = v___y_215_;
v___y_162_ = v_self_242_;
v___y_163_ = v___y_212_;
v___y_164_ = v___y_216_;
v___y_165_ = v___x_236_;
v___y_166_ = v___y_213_;
v___y_167_ = v___x_229_;
v___y_168_ = v___y_217_;
v___y_169_ = v___y_214_;
v___y_170_ = v___y_219_;
v___y_171_ = v_toConstantVal_225_;
v___y_172_ = v___y_210_;
v___y_173_ = v___y_211_;
v___y_174_ = v___y_218_;
v___y_175_ = v___y_253_;
goto v___jp_160_;
}
}
else
{
uint8_t v_tag_256_; 
lean_dec(v___y_251_);
lean_dec_ref(v_self_242_);
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_256_};
return _res;
}
}
else
{
uint8_t v_tag_257_; 
lean_dec_ref(v_self_242_);
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
v_tag_257_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_257_};
return _res;
}
}
else
{
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
v___y_54_ = v_self_242_;
v___y_55_ = v_val_247_;
v___y_56_ = v___x_236_;
v___y_57_ = v___y_210_;
v___y_58_ = v___y_211_;
v___y_59_ = v___y_212_;
v___y_60_ = v___y_213_;
v___y_61_ = v___y_214_;
v___y_62_ = v___y_215_;
v___y_63_ = v___y_216_;
v___y_64_ = v___y_217_;
v___y_65_ = v___y_218_;
v___y_66_ = v___y_219_;
goto v___jp_53_;
}
}
else
{
uint8_t v_tag_258_; 
lean_dec(v_val_247_);
lean_dec_ref(v_self_242_);
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
lean_dec_ref(v_e_41_);
v_tag_258_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_258_};
return _res;
}
}
}
else
{
lean_object* v___x_259_; uint8_t v_tag_260_; 
lean_dec(v___y_244_);
lean_dec_ref(v_self_242_);
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
lean_dec_ref(v_e_41_);
v___x_259_ = lean_box(0);
v_tag_260_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_260_};
return _res;
}
}
else
{
uint8_t v_tag_261_; 
lean_dec_ref(v_self_242_);
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
lean_dec_ref(v_e_41_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_244_, v_tag_261_};
return _res;
}
}
}
else
{
uint8_t v_tag_262_; 
lean_dec(v___x_236_);
lean_dec(v___x_229_);
lean_dec_ref(v_toConstantVal_225_);
lean_dec_ref(v_e_41_);
v_tag_262_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_262_};
return _res;
}
}
}
else
{
lean_object* v___x_263_; uint8_t v_tag_264_; 
lean_dec(v___y_222_);
lean_dec_ref(v_xs_209_);
lean_dec_ref(v_e_41_);
v___x_263_ = lean_box(0);
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_263_, v_tag_264_};
return _res;
}
}
else
{
uint8_t v_tag_265_; 
lean_dec_ref(v_xs_209_);
lean_dec_ref(v_e_41_);
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_222_, v_tag_265_};
return _res;
}
}
else
{
lean_object* v___x_266_; uint8_t v_tag_267_; 
lean_dec(v___x_220_);
lean_dec_ref(v_xs_209_);
lean_dec_ref(v_e_41_);
v___x_266_ = lean_box(0);
v_tag_267_ = 0;
struct lean_results_1 _res = {v___x_266_, v_tag_267_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___boxed(lean_object* v_e_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateCtorIdxUp(v_e_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_a_281_);
lean_dec_ref(v_a_280_);
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
lean_dec(v_a_274_);
return v_res_285_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorIdxHInj(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorIdxHInj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorIdxHInj(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_CtorIdx(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorIdxHInj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_CtorIdx(builtin);
}
#ifdef __cplusplus
}
#endif
