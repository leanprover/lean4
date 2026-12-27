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
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
lean_object* l_Lean_executeReservedNameAction(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
lean_object* l_Lean_isCtorIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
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
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___boxed(lean_object* v_msg_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(v_msg_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp(lean_object* v_e_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v___y_54_; lean_object* v___y_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___y_58_; lean_object* v___y_59_; lean_object* v___y_60_; lean_object* v___y_61_; lean_object* v___y_62_; lean_object* v___y_63_; lean_object* v___y_64_; lean_object* v___y_65_; lean_object* v___y_66_; lean_object* v___y_117_; lean_object* v___y_118_; lean_object* v___y_119_; lean_object* v___y_120_; lean_object* v___y_121_; lean_object* v___y_122_; lean_object* v___y_123_; lean_object* v___y_124_; lean_object* v___y_125_; lean_object* v___y_126_; lean_object* v___y_127_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___y_157_; lean_object* v___y_158_; lean_object* v___y_159_; lean_object* v___y_160_; lean_object* v___y_161_; lean_object* v___y_162_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_166_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v___y_177_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v___y_180_; lean_object* v___y_181_; lean_object* v___y_182_; lean_object* v___y_183_; lean_object* v___y_184_; lean_object* v___y_185_; lean_object* v___y_186_; lean_object* v___y_193_; lean_object* v___y_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_204_; lean_object* v___y_205_; lean_object* v___y_206_; lean_object* v___y_207_; lean_object* v___x_268_; lean_object* v_f_270_; lean_object* v_xs_271_; lean_object* v___y_272_; lean_object* v___y_273_; lean_object* v___y_274_; lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_268_ = l_Lean_instInhabitedExpr;
v___x_392_ = l_Lean_Expr_getAppFn(v_e_41_);
v___x_393_ = l_Lean_Expr_isApp(v_e_41_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; 
v___x_394_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0));
v_f_270_ = v___x_392_;
v_xs_271_ = v___x_394_;
v___y_272_ = v_a_42_;
v___y_273_ = v_a_43_;
v___y_274_ = v_a_44_;
v___y_275_ = v_a_45_;
v___y_276_ = v_a_46_;
v___y_277_ = v_a_47_;
v___y_278_ = v_a_48_;
v___y_279_ = v_a_49_;
v___y_280_ = v_a_50_;
v___y_281_ = v_a_51_;
goto v___jp_269_;
}
else
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = l_Lean_Expr_getAppNumArgs(v_e_41_);
v___x_396_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_395_, v_e_41_);
lean_dec(v___x_395_);
v_f_270_ = v___x_392_;
v_xs_271_ = v___x_396_;
v___y_272_ = v_a_42_;
v___y_273_ = v_a_43_;
v___y_274_ = v_a_44_;
v___y_275_ = v_a_45_;
v___y_276_ = v_a_46_;
v___y_277_ = v_a_47_;
v___y_278_ = v_a_48_;
v___y_279_ = v_a_49_;
v___y_280_ = v_a_50_;
v___y_281_ = v_a_51_;
goto v___jp_269_;
}
v___jp_53_:
{
lean_object* v_cidx_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v_cidx_67_ = lean_ctor_get(v___y_56_, 2);
lean_inc(v_cidx_67_);
lean_dec_ref(v___y_56_);
v___x_68_ = l_Lean_mkNatLit(v_cidx_67_);
v___x_69_ = l_Lean_Meta_Sym_shareCommon(v___x_68_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_69_) == 0)
{
lean_object* v_a_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v_a_70_ = lean_ctor_get(v___x_69_, 0);
lean_inc_n(v_a_70_, 2);
lean_dec_ref_known(v___x_69_, 1);
v___x_71_ = lean_unsigned_to_nat(0u);
v___x_72_ = lean_box(0);
v___x_73_ = lean_grind_internalize(v_a_70_, v___x_71_, v___x_72_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_73_) == 0)
{
lean_object* v___x_74_; 
lean_dec_ref_known(v___x_73_, 1);
v___x_74_ = lean_grind_mk_eq_proof(v___y_55_, v___y_54_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_74_) == 0)
{
lean_object* v_a_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v_a_75_ = lean_ctor_get(v___x_74_, 0);
lean_inc(v_a_75_);
lean_dec_ref_known(v___x_74_, 1);
v___x_76_ = l_Lean_Expr_appFn_x21(v_e_41_);
v___x_77_ = l_Lean_Meta_mkCongrArg(v___x_76_, v_a_75_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_77_) == 0)
{
lean_object* v_a_78_; lean_object* v___x_79_; 
v_a_78_ = lean_ctor_get(v___x_77_, 0);
lean_inc(v_a_78_);
lean_dec_ref_known(v___x_77_, 1);
lean_inc(v_a_70_);
lean_inc_ref(v_e_41_);
v___x_79_ = l_Lean_Meta_mkEq(v_e_41_, v_a_70_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
if (lean_ptr_tag(v___x_79_) == 0)
{
lean_object* v_a_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; 
v_a_80_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_a_80_);
lean_dec_ref_known(v___x_79_, 1);
v___x_81_ = l_Lean_Meta_mkExpectedPropHint(v_a_78_, v_a_80_);
v___x_82_ = 0;
v___x_83_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_41_, v_a_70_, v___x_81_, v___x_82_, v___y_57_, v___y_59_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
return v___x_83_;
}
else
{
lean_object* v_a_84_; lean_object* v___x_86_; uint8_t v_isShared_87_; uint8_t v_isSharedCheck_91_; 
lean_dec(v_a_78_);
lean_dec(v_a_70_);
lean_dec_ref(v_e_41_);
v_a_84_ = lean_ctor_get(v___x_79_, 0);
v_isSharedCheck_91_ = !lean_is_exclusive(v___x_79_);
if (v_isSharedCheck_91_ == 0)
{
v___x_86_ = v___x_79_;
v_isShared_87_ = v_isSharedCheck_91_;
goto v_resetjp_85_;
}
else
{
lean_inc(v_a_84_);
lean_dec(v___x_79_);
v___x_86_ = lean_box(0);
v_isShared_87_ = v_isSharedCheck_91_;
goto v_resetjp_85_;
}
v_resetjp_85_:
{
lean_object* v___x_89_; 
if (v_isShared_87_ == 0)
{
v___x_89_ = v___x_86_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v_a_84_);
v___x_89_ = v_reuseFailAlloc_90_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
return v___x_89_;
}
}
}
}
else
{
lean_object* v_a_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_99_; 
lean_dec(v_a_70_);
lean_dec_ref(v_e_41_);
v_a_92_ = lean_ctor_get(v___x_77_, 0);
v_isSharedCheck_99_ = !lean_is_exclusive(v___x_77_);
if (v_isSharedCheck_99_ == 0)
{
v___x_94_ = v___x_77_;
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_a_92_);
lean_dec(v___x_77_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_97_; 
if (v_isShared_95_ == 0)
{
v___x_97_ = v___x_94_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_a_92_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
else
{
lean_object* v_a_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_107_; 
lean_dec(v_a_70_);
lean_dec_ref(v_e_41_);
v_a_100_ = lean_ctor_get(v___x_74_, 0);
v_isSharedCheck_107_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_107_ == 0)
{
v___x_102_ = v___x_74_;
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_a_100_);
lean_dec(v___x_74_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_105_; 
if (v_isShared_103_ == 0)
{
v___x_105_ = v___x_102_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_a_100_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
}
else
{
lean_dec(v_a_70_);
lean_dec_ref(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v_e_41_);
return v___x_73_;
}
}
else
{
lean_object* v_a_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_115_; 
lean_dec_ref(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec_ref(v_e_41_);
v_a_108_ = lean_ctor_get(v___x_69_, 0);
v_isSharedCheck_115_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_115_ == 0)
{
v___x_110_ = v___x_69_;
v_isShared_111_ = v_isSharedCheck_115_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_a_108_);
lean_dec(v___x_69_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_115_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_113_; 
if (v_isShared_111_ == 0)
{
v___x_113_ = v___x_110_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v_a_108_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
}
}
v___jp_116_:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = l_Lean_mkAppN(v___y_124_, v___y_127_);
lean_dec_ref(v___y_127_);
v___x_129_ = l_Lean_Expr_app___override(v___x_128_, v___y_117_);
lean_inc_ref(v___x_129_);
v___x_130_ = lean_infer_type(v___x_129_, v___y_118_, v___y_126_, v___y_120_, v___y_121_);
if (lean_ptr_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_a_131_);
lean_dec_ref_known(v___x_130_, 1);
v___x_132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_132_, 0, v___y_119_);
v___x_133_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
v___x_134_ = lean_box(1);
v___x_135_ = l_Lean_Meta_Grind_addNewRawFact___redArg(v___x_129_, v_a_131_, v___y_125_, v___x_133_, v___x_134_, v___y_123_, v___y_122_, v___y_118_, v___y_126_, v___y_120_, v___y_121_);
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_143_; 
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_143_ == 0)
{
lean_object* v_unused_144_; 
v_unused_144_ = lean_ctor_get(v___x_135_, 0);
lean_dec(v_unused_144_);
v___x_137_ = v___x_135_;
v_isShared_138_ = v_isSharedCheck_143_;
goto v_resetjp_136_;
}
else
{
lean_dec(v___x_135_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_143_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_139_ = lean_box(0);
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 0, v___x_139_);
v___x_141_ = v___x_137_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v___x_139_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
else
{
return v___x_135_;
}
}
else
{
lean_object* v_a_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_152_; 
lean_dec_ref(v___x_129_);
lean_dec(v___y_125_);
lean_dec(v___y_119_);
v_a_145_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_152_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_152_ == 0)
{
v___x_147_ = v___x_130_;
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_a_145_);
lean_dec(v___x_130_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_150_; 
if (v_isShared_148_ == 0)
{
v___x_150_ = v___x_147_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_a_145_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
}
v___jp_153_:
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_167_ = l_Lean_mkAppN(v___y_154_, v___y_166_);
lean_dec_ref(v___y_166_);
v___x_168_ = l_Lean_Expr_app___override(v___x_167_, v___y_156_);
v___x_169_ = l_Lean_Expr_isApp(v___y_160_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
lean_dec_ref(v___y_160_);
v___x_170_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0));
v___y_117_ = v___y_155_;
v___y_118_ = v___y_157_;
v___y_119_ = v___y_161_;
v___y_120_ = v___y_162_;
v___y_121_ = v___y_163_;
v___y_122_ = v___y_164_;
v___y_123_ = v___y_158_;
v___y_124_ = v___x_168_;
v___y_125_ = v___y_165_;
v___y_126_ = v___y_159_;
v___y_127_ = v___x_170_;
goto v___jp_116_;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = l_Lean_Expr_getAppNumArgs(v___y_160_);
v___x_172_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_171_, v___y_160_);
lean_dec_ref(v___y_160_);
lean_dec(v___x_171_);
v___y_117_ = v___y_155_;
v___y_118_ = v___y_157_;
v___y_119_ = v___y_161_;
v___y_120_ = v___y_162_;
v___y_121_ = v___y_163_;
v___y_122_ = v___y_164_;
v___y_123_ = v___y_158_;
v___y_124_ = v___x_168_;
v___y_125_ = v___y_165_;
v___y_126_ = v___y_159_;
v___y_127_ = v___x_172_;
goto v___jp_116_;
}
}
v___jp_173_:
{
lean_object* v___x_187_; uint8_t v___x_188_; 
lean_inc(v___y_178_);
v___x_187_ = l_Lean_mkConst(v___y_178_, v___y_180_);
v___x_188_ = l_Lean_Expr_isApp(v___y_174_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; 
lean_dec_ref(v___y_174_);
v___x_189_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCtorIdxUp___closed__0));
v___y_154_ = v___x_187_;
v___y_155_ = v___y_175_;
v___y_156_ = v___y_177_;
v___y_157_ = v___y_183_;
v___y_158_ = v___y_181_;
v___y_159_ = v___y_184_;
v___y_160_ = v___y_176_;
v___y_161_ = v___y_178_;
v___y_162_ = v___y_185_;
v___y_163_ = v___y_186_;
v___y_164_ = v___y_182_;
v___y_165_ = v___y_179_;
v___y_166_ = v___x_189_;
goto v___jp_153_;
}
else
{
lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_190_ = l_Lean_Expr_getAppNumArgs(v___y_174_);
v___x_191_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_190_, v___y_174_);
lean_dec_ref(v___y_174_);
lean_dec(v___x_190_);
v___y_154_ = v___x_187_;
v___y_155_ = v___y_175_;
v___y_156_ = v___y_177_;
v___y_157_ = v___y_183_;
v___y_158_ = v___y_181_;
v___y_159_ = v___y_184_;
v___y_160_ = v___y_176_;
v___y_161_ = v___y_178_;
v___y_162_ = v___y_185_;
v___y_163_ = v___y_186_;
v___y_164_ = v___y_182_;
v___y_165_ = v___y_179_;
v___y_166_ = v___x_191_;
goto v___jp_153_;
}
}
v___jp_192_:
{
lean_object* v___x_208_; 
lean_inc_ref(v___y_196_);
v___x_208_ = lean_infer_type(v___y_196_, v___y_206_, v___y_204_, v___y_197_, v___y_205_);
if (lean_ptr_tag(v___x_208_) == 0)
{
lean_object* v_a_209_; lean_object* v___x_210_; 
v_a_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_a_209_);
lean_dec_ref_known(v___x_208_, 1);
v___x_210_ = l_Lean_Meta_whnfD(v_a_209_, v___y_206_, v___y_204_, v___y_197_, v___y_205_);
if (lean_ptr_tag(v___x_210_) == 0)
{
lean_object* v_a_211_; lean_object* v___x_212_; 
v_a_211_ = lean_ctor_get(v___x_210_, 0);
lean_inc(v_a_211_);
lean_dec_ref_known(v___x_210_, 1);
lean_inc_ref(v___y_193_);
v___x_212_ = lean_infer_type(v___y_193_, v___y_206_, v___y_204_, v___y_197_, v___y_205_);
if (lean_ptr_tag(v___x_212_) == 0)
{
lean_object* v_a_213_; lean_object* v___x_214_; 
v_a_213_ = lean_ctor_get(v___x_212_, 0);
lean_inc(v_a_213_);
lean_dec_ref_known(v___x_212_, 1);
v___x_214_ = l_Lean_Meta_whnfD(v_a_213_, v___y_206_, v___y_204_, v___y_197_, v___y_205_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_235_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
v_isSharedCheck_235_ = !lean_is_exclusive(v___x_214_);
if (v_isSharedCheck_235_ == 0)
{
v___x_217_ = v___x_214_;
v_isShared_218_ = v_isSharedCheck_235_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_a_215_);
lean_dec(v___x_214_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_235_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v_name_219_; uint8_t v___x_220_; 
v_name_219_ = lean_ctor_get(v___y_195_, 0);
lean_inc(v_name_219_);
lean_dec_ref(v___y_195_);
lean_inc(v___y_201_);
v___x_220_ = l_Lean_Expr_isAppOfArity(v_a_211_, v_name_219_, v___y_201_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; 
lean_dec(v_name_219_);
lean_del_object(v___x_217_);
lean_dec(v_a_215_);
lean_dec(v_a_211_);
lean_dec(v___y_207_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_193_);
v___x_221_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4, &l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateCtorIdxUp___closed__4);
v___x_222_ = l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(v___x_221_, v___y_200_, v___y_202_, v___y_199_, v___y_194_, v___y_198_, v___y_203_, v___y_206_, v___y_204_, v___y_197_, v___y_205_);
return v___x_222_;
}
else
{
uint8_t v___x_223_; 
v___x_223_ = l_Lean_Expr_isAppOfArity(v_a_215_, v_name_219_, v___y_201_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; lean_object* v___x_226_; 
lean_dec(v_name_219_);
lean_dec(v_a_215_);
lean_dec(v_a_211_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_193_);
v___x_224_ = lean_box(0);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 0, v___x_224_);
v___x_226_ = v___x_217_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_224_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v_env_232_; uint8_t v___x_233_; 
lean_del_object(v___x_217_);
v___x_228_ = l_Lean_Expr_getAppFn(v_a_211_);
v___x_229_ = l_Lean_Expr_constLevels_x21(v___x_228_);
lean_dec_ref(v___x_228_);
v___x_230_ = l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(v_name_219_);
v___x_231_ = lean_st_ref_get(v___y_205_);
v_env_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc_ref(v_env_232_);
lean_dec(v___x_231_);
v___x_233_ = l_Lean_Environment_containsOnBranch(v_env_232_, v___x_230_);
lean_dec_ref(v_env_232_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; 
lean_inc(v___x_230_);
v___x_234_ = l_Lean_executeReservedNameAction(v___x_230_, v___y_197_, v___y_205_);
if (lean_ptr_tag(v___x_234_) == 0)
{
lean_dec_ref_known(v___x_234_, 1);
v___y_174_ = v_a_211_;
v___y_175_ = v___y_193_;
v___y_176_ = v_a_215_;
v___y_177_ = v___y_196_;
v___y_178_ = v___x_230_;
v___y_179_ = v___y_207_;
v___y_180_ = v___x_229_;
v___y_181_ = v___y_200_;
v___y_182_ = v___y_199_;
v___y_183_ = v___y_206_;
v___y_184_ = v___y_204_;
v___y_185_ = v___y_197_;
v___y_186_ = v___y_205_;
goto v___jp_173_;
}
else
{
lean_dec(v___x_230_);
lean_dec(v___x_229_);
lean_dec(v_a_215_);
lean_dec(v_a_211_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_193_);
return v___x_234_;
}
}
else
{
v___y_174_ = v_a_211_;
v___y_175_ = v___y_193_;
v___y_176_ = v_a_215_;
v___y_177_ = v___y_196_;
v___y_178_ = v___x_230_;
v___y_179_ = v___y_207_;
v___y_180_ = v___x_229_;
v___y_181_ = v___y_200_;
v___y_182_ = v___y_199_;
v___y_183_ = v___y_206_;
v___y_184_ = v___y_204_;
v___y_185_ = v___y_197_;
v___y_186_ = v___y_205_;
goto v___jp_173_;
}
}
}
}
}
else
{
lean_object* v_a_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_243_; 
lean_dec(v_a_211_);
lean_dec(v___y_207_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec_ref(v___y_193_);
v_a_236_ = lean_ctor_get(v___x_214_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v___x_214_);
if (v_isSharedCheck_243_ == 0)
{
v___x_238_ = v___x_214_;
v_isShared_239_ = v_isSharedCheck_243_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_a_236_);
lean_dec(v___x_214_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_243_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_241_; 
if (v_isShared_239_ == 0)
{
v___x_241_ = v___x_238_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_a_236_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
}
}
else
{
lean_object* v_a_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_251_; 
lean_dec(v_a_211_);
lean_dec(v___y_207_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec_ref(v___y_193_);
v_a_244_ = lean_ctor_get(v___x_212_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v___x_212_);
if (v_isSharedCheck_251_ == 0)
{
v___x_246_ = v___x_212_;
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_a_244_);
lean_dec(v___x_212_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_a_244_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
}
}
else
{
lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_259_; 
lean_dec(v___y_207_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec_ref(v___y_193_);
v_a_252_ = lean_ctor_get(v___x_210_, 0);
v_isSharedCheck_259_ = !lean_is_exclusive(v___x_210_);
if (v_isSharedCheck_259_ == 0)
{
v___x_254_ = v___x_210_;
v_isShared_255_ = v_isSharedCheck_259_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_dec(v___x_210_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_259_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_257_; 
if (v_isShared_255_ == 0)
{
v___x_257_ = v___x_254_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_a_252_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
}
}
else
{
lean_object* v_a_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_267_; 
lean_dec(v___y_207_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec_ref(v___y_193_);
v_a_260_ = lean_ctor_get(v___x_208_, 0);
v_isSharedCheck_267_ = !lean_is_exclusive(v___x_208_);
if (v_isSharedCheck_267_ == 0)
{
v___x_262_ = v___x_208_;
v_isShared_263_ = v_isSharedCheck_267_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_a_260_);
lean_dec(v___x_208_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_267_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_265_; 
if (v_isShared_263_ == 0)
{
v___x_265_ = v___x_262_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_a_260_);
v___x_265_ = v_reuseFailAlloc_266_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
return v___x_265_;
}
}
}
}
v___jp_269_:
{
lean_object* v___x_282_; 
v___x_282_ = l_Lean_Expr_constName_x3f(v_f_270_);
lean_dec_ref(v_f_270_);
if (lean_obj_tag(v___x_282_) == 1)
{
lean_object* v_val_283_; lean_object* v___x_284_; 
v_val_283_ = lean_ctor_get(v___x_282_, 0);
lean_inc(v_val_283_);
lean_dec_ref_known(v___x_282_, 1);
v___x_284_ = l_Lean_isCtorIdx_x3f___redArg(v_val_283_, v___y_281_);
lean_dec(v_val_283_);
if (lean_ptr_tag(v___x_284_) == 0)
{
lean_object* v_a_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_381_; 
v_a_285_ = lean_ctor_get(v___x_284_, 0);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_284_);
if (v_isSharedCheck_381_ == 0)
{
v___x_287_ = v___x_284_;
v_isShared_288_ = v_isSharedCheck_381_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_a_285_);
lean_dec(v___x_284_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_381_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
if (lean_obj_tag(v_a_285_) == 1)
{
lean_object* v_val_289_; lean_object* v_toConstantVal_290_; lean_object* v_numParams_291_; lean_object* v_numIndices_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v_val_289_ = lean_ctor_get(v_a_285_, 0);
lean_inc(v_val_289_);
lean_dec_ref_known(v_a_285_, 1);
v_toConstantVal_290_ = lean_ctor_get(v_val_289_, 0);
lean_inc_ref(v_toConstantVal_290_);
v_numParams_291_ = lean_ctor_get(v_val_289_, 1);
lean_inc(v_numParams_291_);
v_numIndices_292_ = lean_ctor_get(v_val_289_, 2);
lean_inc(v_numIndices_292_);
lean_dec(v_val_289_);
v___x_293_ = lean_array_get_size(v_xs_271_);
v___x_294_ = lean_nat_add(v_numParams_291_, v_numIndices_292_);
lean_dec(v_numIndices_292_);
lean_dec(v_numParams_291_);
v___x_295_ = lean_unsigned_to_nat(1u);
v___x_296_ = lean_nat_add(v___x_294_, v___x_295_);
v___x_297_ = lean_nat_dec_eq(v___x_293_, v___x_296_);
lean_dec(v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_300_; 
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
lean_dec_ref(v_xs_271_);
lean_dec_ref(v_e_41_);
v___x_298_ = lean_box(0);
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 0, v___x_298_);
v___x_300_ = v___x_287_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
else
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
lean_del_object(v___x_287_);
v___x_302_ = lean_nat_sub(v___x_293_, v___x_295_);
v___x_303_ = lean_array_get(v___x_268_, v_xs_271_, v___x_302_);
lean_dec(v___x_302_);
lean_dec_ref(v_xs_271_);
lean_inc(v___x_303_);
v___x_304_ = l_Lean_Meta_Grind_getRootENode___redArg(v___x_303_, v___y_272_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
if (lean_ptr_tag(v___x_304_) == 0)
{
lean_object* v_a_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_368_; 
v_a_305_ = lean_ctor_get(v___x_304_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_368_ == 0)
{
v___x_307_ = v___x_304_;
v_isShared_308_ = v_isSharedCheck_368_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_a_305_);
lean_dec(v___x_304_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_368_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
uint8_t v_ctor_309_; 
v_ctor_309_ = lean_ctor_get_uint8(v_a_305_, sizeof(void*)*12 + 2);
if (v_ctor_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_312_; 
lean_dec(v_a_305_);
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
lean_dec_ref(v_e_41_);
v___x_310_ = lean_box(0);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 0, v___x_310_);
v___x_312_ = v___x_307_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_310_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
else
{
lean_object* v_self_314_; uint8_t v_heqProofs_315_; lean_object* v___x_316_; 
lean_del_object(v___x_307_);
v_self_314_ = lean_ctor_get(v_a_305_, 0);
lean_inc_ref_n(v_self_314_, 2);
v_heqProofs_315_ = lean_ctor_get_uint8(v_a_305_, sizeof(void*)*12 + 4);
lean_dec(v_a_305_);
v___x_316_ = l_Lean_Meta_isConstructorApp_x3f(v_self_314_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
if (lean_ptr_tag(v___x_316_) == 0)
{
lean_object* v_a_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_359_; 
v_a_317_ = lean_ctor_get(v___x_316_, 0);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_316_);
if (v_isSharedCheck_359_ == 0)
{
v___x_319_ = v___x_316_;
v_isShared_320_ = v_isSharedCheck_359_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_a_317_);
lean_dec(v___x_316_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_359_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
if (lean_obj_tag(v_a_317_) == 1)
{
lean_del_object(v___x_319_);
if (v_heqProofs_315_ == 0)
{
lean_object* v_val_321_; 
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
v_val_321_ = lean_ctor_get(v_a_317_, 0);
lean_inc(v_val_321_);
lean_dec_ref_known(v_a_317_, 1);
v___y_54_ = v_self_314_;
v___y_55_ = v___x_303_;
v___y_56_ = v_val_321_;
v___y_57_ = v___y_272_;
v___y_58_ = v___y_273_;
v___y_59_ = v___y_274_;
v___y_60_ = v___y_275_;
v___y_61_ = v___y_276_;
v___y_62_ = v___y_277_;
v___y_63_ = v___y_278_;
v___y_64_ = v___y_279_;
v___y_65_ = v___y_280_;
v___y_66_ = v___y_281_;
goto v___jp_53_;
}
else
{
lean_object* v_val_322_; lean_object* v___x_323_; 
v_val_322_ = lean_ctor_get(v_a_317_, 0);
lean_inc(v_val_322_);
lean_dec_ref_known(v_a_317_, 1);
lean_inc_ref(v_self_314_);
lean_inc(v___x_303_);
v___x_323_ = l_Lean_Meta_Grind_hasSameType(v___x_303_, v_self_314_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
if (lean_ptr_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; uint8_t v___x_325_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_324_);
lean_dec_ref_known(v___x_323_, 1);
v___x_325_ = lean_unbox(v_a_324_);
lean_dec(v_a_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; 
lean_dec(v_val_322_);
lean_dec_ref(v_e_41_);
v___x_326_ = l_Lean_Meta_Grind_getGeneration___redArg(v___x_303_, v___y_272_);
if (lean_ptr_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v___x_328_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
lean_inc(v_a_327_);
lean_dec_ref_known(v___x_326_, 1);
v___x_328_ = l_Lean_Meta_Grind_getGeneration___redArg(v_self_314_, v___y_272_);
if (lean_ptr_tag(v___x_328_) == 0)
{
lean_object* v_a_329_; uint8_t v___x_330_; 
v_a_329_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_a_329_);
lean_dec_ref_known(v___x_328_, 1);
v___x_330_ = lean_nat_dec_le(v_a_327_, v_a_329_);
if (v___x_330_ == 0)
{
lean_dec(v_a_329_);
v___y_193_ = v_self_314_;
v___y_194_ = v___y_275_;
v___y_195_ = v_toConstantVal_290_;
v___y_196_ = v___x_303_;
v___y_197_ = v___y_280_;
v___y_198_ = v___y_276_;
v___y_199_ = v___y_274_;
v___y_200_ = v___y_272_;
v___y_201_ = v___x_294_;
v___y_202_ = v___y_273_;
v___y_203_ = v___y_277_;
v___y_204_ = v___y_279_;
v___y_205_ = v___y_281_;
v___y_206_ = v___y_278_;
v___y_207_ = v_a_327_;
goto v___jp_192_;
}
else
{
lean_dec(v_a_327_);
v___y_193_ = v_self_314_;
v___y_194_ = v___y_275_;
v___y_195_ = v_toConstantVal_290_;
v___y_196_ = v___x_303_;
v___y_197_ = v___y_280_;
v___y_198_ = v___y_276_;
v___y_199_ = v___y_274_;
v___y_200_ = v___y_272_;
v___y_201_ = v___x_294_;
v___y_202_ = v___y_273_;
v___y_203_ = v___y_277_;
v___y_204_ = v___y_279_;
v___y_205_ = v___y_281_;
v___y_206_ = v___y_278_;
v___y_207_ = v_a_329_;
goto v___jp_192_;
}
}
else
{
lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_338_; 
lean_dec(v_a_327_);
lean_dec_ref(v_self_314_);
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
v_a_331_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_338_ == 0)
{
v___x_333_ = v___x_328_;
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_dec(v___x_328_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_331_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
}
else
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_346_; 
lean_dec_ref(v_self_314_);
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
v_a_339_ = lean_ctor_get(v___x_326_, 0);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_326_);
if (v_isSharedCheck_346_ == 0)
{
v___x_341_ = v___x_326_;
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v___x_326_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_a_339_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
else
{
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
v___y_54_ = v_self_314_;
v___y_55_ = v___x_303_;
v___y_56_ = v_val_322_;
v___y_57_ = v___y_272_;
v___y_58_ = v___y_273_;
v___y_59_ = v___y_274_;
v___y_60_ = v___y_275_;
v___y_61_ = v___y_276_;
v___y_62_ = v___y_277_;
v___y_63_ = v___y_278_;
v___y_64_ = v___y_279_;
v___y_65_ = v___y_280_;
v___y_66_ = v___y_281_;
goto v___jp_53_;
}
}
else
{
lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_354_; 
lean_dec(v_val_322_);
lean_dec_ref(v_self_314_);
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
lean_dec_ref(v_e_41_);
v_a_347_ = lean_ctor_get(v___x_323_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_323_);
if (v_isSharedCheck_354_ == 0)
{
v___x_349_ = v___x_323_;
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_dec(v___x_323_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_352_; 
if (v_isShared_350_ == 0)
{
v___x_352_ = v___x_349_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_a_347_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
}
else
{
lean_object* v___x_355_; lean_object* v___x_357_; 
lean_dec(v_a_317_);
lean_dec_ref(v_self_314_);
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
lean_dec_ref(v_e_41_);
v___x_355_ = lean_box(0);
if (v_isShared_320_ == 0)
{
lean_ctor_set(v___x_319_, 0, v___x_355_);
v___x_357_ = v___x_319_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
else
{
lean_object* v_a_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_367_; 
lean_dec_ref(v_self_314_);
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
lean_dec_ref(v_e_41_);
v_a_360_ = lean_ctor_get(v___x_316_, 0);
v_isSharedCheck_367_ = !lean_is_exclusive(v___x_316_);
if (v_isSharedCheck_367_ == 0)
{
v___x_362_ = v___x_316_;
v_isShared_363_ = v_isSharedCheck_367_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_a_360_);
lean_dec(v___x_316_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_367_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_365_; 
if (v_isShared_363_ == 0)
{
v___x_365_ = v___x_362_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v_a_360_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
}
}
else
{
lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_376_; 
lean_dec(v___x_303_);
lean_dec(v___x_294_);
lean_dec_ref(v_toConstantVal_290_);
lean_dec_ref(v_e_41_);
v_a_369_ = lean_ctor_get(v___x_304_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_376_ == 0)
{
v___x_371_ = v___x_304_;
v_isShared_372_ = v_isSharedCheck_376_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v___x_304_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_376_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_374_; 
if (v_isShared_372_ == 0)
{
v___x_374_ = v___x_371_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_a_369_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
}
}
else
{
lean_object* v___x_377_; lean_object* v___x_379_; 
lean_dec(v_a_285_);
lean_dec_ref(v_xs_271_);
lean_dec_ref(v_e_41_);
v___x_377_ = lean_box(0);
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 0, v___x_377_);
v___x_379_ = v___x_287_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v___x_377_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
}
}
else
{
lean_object* v_a_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_389_; 
lean_dec_ref(v_xs_271_);
lean_dec_ref(v_e_41_);
v_a_382_ = lean_ctor_get(v___x_284_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_284_);
if (v_isSharedCheck_389_ == 0)
{
v___x_384_ = v___x_284_;
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_a_382_);
lean_dec(v___x_284_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_387_; 
if (v_isShared_385_ == 0)
{
v___x_387_ = v___x_384_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_a_382_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; 
lean_dec(v___x_282_);
lean_dec_ref(v_xs_271_);
lean_dec_ref(v_e_41_);
v___x_390_ = lean_box(0);
v___x_391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
return v___x_391_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___boxed(lean_object* v_e_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_Meta_Grind_propagateCtorIdxUp(v_e_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
lean_dec(v_a_403_);
lean_dec_ref(v_a_402_);
lean_dec(v_a_401_);
lean_dec_ref(v_a_400_);
lean_dec(v_a_399_);
lean_dec(v_a_398_);
return v_res_409_;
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
