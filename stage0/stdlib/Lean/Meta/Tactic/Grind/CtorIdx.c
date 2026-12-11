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
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_isCtorIdx_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
lean_object* l_Lean_executeReservedNameAction(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.Tactic.Grind.CtorIdx"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__1 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__1_value;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.Grind.propagateCtorIdxUp"};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__2 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__2_value;
static const lean_string_object l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 162, .m_capacity = 162, .m_length = 161, .m_data = "assertion violation: aType.isAppOfArity indInfo.name (indInfo.numParams + indInfo.numIndices)\n      -- both types should be headed by the same type former\n      "};
static const lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__3 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__3_value;
static lean_once_cell_t l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__4;
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v___x_14_; lean_object* v___x_50067__overap_15_; lean_object* v___x_16_; 
v___x_14_ = lean_obj_once(&l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0, &l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0_once, _init_l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0___closed__0);
v___x_50067__overap_15_ = lean_panic_fn_borrowed(v___x_14_, v_msg_2_);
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
v___x_16_ = lean_apply_11(v___x_50067__overap_15_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, lean_box(0));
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
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0(void){
_start:
{
lean_object* v___x_30_; lean_object* v_dummy_31_; 
v___x_30_ = lean_box(0);
v_dummy_31_ = l_Lean_Expr_sort___override(v___x_30_);
return v_dummy_31_;
}
}
static lean_object* _init_l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__4(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_35_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__3));
v___x_36_ = lean_unsigned_to_nat(6u);
v___x_37_ = lean_unsigned_to_nat(37u);
v___x_38_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__2));
v___x_39_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__1));
v___x_40_ = l_mkPanicMessageWithDecl(v___x_39_, v___x_38_, v___x_37_, v___x_36_, v___x_35_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1(lean_object* v_e_41_, lean_object* v_x_42_, lean_object* v_x_43_, lean_object* v_x_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
if (lean_obj_tag(v_x_42_) == 5)
{
lean_object* v_fn_56_; lean_object* v_arg_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v_fn_56_ = lean_ctor_get(v_x_42_, 0);
lean_inc_ref(v_fn_56_);
v_arg_57_ = lean_ctor_get(v_x_42_, 1);
lean_inc_ref(v_arg_57_);
lean_dec_ref_known(v_x_42_, 2);
v___x_58_ = lean_array_set(v_x_43_, v_x_44_, v_arg_57_);
v___x_59_ = lean_unsigned_to_nat(1u);
v___x_60_ = lean_nat_sub(v_x_44_, v___x_59_);
lean_dec(v_x_44_);
v_x_42_ = v_fn_56_;
v_x_43_ = v___x_58_;
v_x_44_ = v___x_60_;
goto _start;
}
else
{
lean_object* v___x_62_; 
lean_dec(v_x_44_);
v___x_62_ = l_Lean_Expr_constName_x3f(v_x_42_);
lean_dec_ref(v_x_42_);
if (lean_obj_tag(v___x_62_) == 0)
{
lean_object* v___x_63_; lean_object* v___x_64_; 
lean_dec_ref(v_x_43_);
lean_dec_ref(v_e_41_);
v___x_63_ = lean_box(0);
v___x_64_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
return v___x_64_;
}
else
{
lean_object* v_val_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_354_; 
v_val_65_ = lean_ctor_get(v___x_62_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_62_);
if (v_isSharedCheck_354_ == 0)
{
v___x_67_ = v___x_62_;
v_isShared_68_ = v_isSharedCheck_354_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_val_65_);
lean_dec(v___x_62_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_354_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = l_Lean_instInhabitedExpr;
v___x_70_ = l_Lean_isCtorIdx_x3f___redArg(v_val_65_, v___y_54_);
if (lean_obj_tag(v___x_70_) == 0)
{
lean_object* v_a_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_345_; 
v_a_71_ = lean_ctor_get(v___x_70_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_70_);
if (v_isSharedCheck_345_ == 0)
{
v___x_73_ = v___x_70_;
v_isShared_74_ = v_isSharedCheck_345_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_a_71_);
lean_dec(v___x_70_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_345_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
if (lean_obj_tag(v_a_71_) == 0)
{
lean_object* v___x_75_; lean_object* v___x_77_; 
lean_del_object(v___x_67_);
lean_dec_ref(v_x_43_);
lean_dec_ref(v_e_41_);
v___x_75_ = lean_box(0);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 0, v___x_75_);
v___x_77_ = v___x_73_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_75_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
else
{
lean_object* v_val_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_344_; 
v_val_79_ = lean_ctor_get(v_a_71_, 0);
v_isSharedCheck_344_ = !lean_is_exclusive(v_a_71_);
if (v_isSharedCheck_344_ == 0)
{
v___x_81_ = v_a_71_;
v_isShared_82_ = v_isSharedCheck_344_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_val_79_);
lean_dec(v_a_71_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_344_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v_toConstantVal_83_; lean_object* v_numParams_84_; lean_object* v_numIndices_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; 
v_toConstantVal_83_ = lean_ctor_get(v_val_79_, 0);
lean_inc_ref(v_toConstantVal_83_);
v_numParams_84_ = lean_ctor_get(v_val_79_, 1);
lean_inc(v_numParams_84_);
v_numIndices_85_ = lean_ctor_get(v_val_79_, 2);
lean_inc(v_numIndices_85_);
lean_dec(v_val_79_);
v___x_86_ = lean_array_get_size(v_x_43_);
v___x_87_ = lean_nat_add(v_numParams_84_, v_numIndices_85_);
lean_dec(v_numIndices_85_);
lean_dec(v_numParams_84_);
v___x_88_ = lean_unsigned_to_nat(1u);
v___x_89_ = lean_nat_add(v___x_87_, v___x_88_);
v___x_90_ = lean_nat_dec_eq(v___x_86_, v___x_89_);
lean_dec(v___x_89_);
if (v___x_90_ == 0)
{
lean_object* v___x_91_; lean_object* v___x_93_; 
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
lean_dec_ref(v_x_43_);
lean_dec_ref(v_e_41_);
v___x_91_ = lean_box(0);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 0, v___x_91_);
v___x_93_ = v___x_73_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v___x_91_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
else
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
lean_del_object(v___x_73_);
v___x_95_ = lean_nat_sub(v___x_86_, v___x_88_);
v___x_96_ = lean_array_get(v___x_69_, v_x_43_, v___x_95_);
lean_dec(v___x_95_);
lean_dec_ref(v_x_43_);
lean_inc(v___x_96_);
v___x_97_ = l_Lean_Meta_Grind_getRootENode___redArg(v___x_96_, v___y_45_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_97_) == 0)
{
lean_object* v_a_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_335_; 
v_a_98_ = lean_ctor_get(v___x_97_, 0);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_97_);
if (v_isSharedCheck_335_ == 0)
{
v___x_100_ = v___x_97_;
v_isShared_101_ = v_isSharedCheck_335_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_a_98_);
lean_dec(v___x_97_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_335_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v_self_102_; uint8_t v_ctor_103_; uint8_t v_heqProofs_104_; lean_object* v___y_106_; lean_object* v___y_107_; lean_object* v___y_108_; lean_object* v___y_109_; lean_object* v___y_110_; lean_object* v___y_111_; lean_object* v___y_112_; lean_object* v___y_113_; lean_object* v___y_114_; lean_object* v___y_115_; lean_object* v___y_116_; 
v_self_102_ = lean_ctor_get(v_a_98_, 0);
lean_inc_ref(v_self_102_);
v_ctor_103_ = lean_ctor_get_uint8(v_a_98_, sizeof(void*)*12 + 2);
v_heqProofs_104_ = lean_ctor_get_uint8(v_a_98_, sizeof(void*)*12 + 4);
lean_dec(v_a_98_);
if (v_ctor_103_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_160_; 
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
lean_dec_ref(v_e_41_);
v___x_158_ = lean_box(0);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 0, v___x_158_);
v___x_160_ = v___x_100_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
else
{
lean_object* v___x_162_; 
lean_del_object(v___x_100_);
lean_inc_ref(v_self_102_);
v___x_162_ = l_Lean_Meta_isConstructorApp_x3f(v_self_102_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_326_; 
v_a_163_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_326_ == 0)
{
v___x_165_ = v___x_162_;
v_isShared_166_ = v_isSharedCheck_326_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v___x_162_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_326_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
if (lean_obj_tag(v_a_163_) == 0)
{
lean_object* v___x_167_; lean_object* v___x_169_; 
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
lean_dec_ref(v_e_41_);
v___x_167_ = lean_box(0);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_167_);
v___x_169_ = v___x_165_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_167_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
else
{
lean_object* v_val_171_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v___y_177_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v___y_180_; lean_object* v___y_181_; lean_object* v___y_182_; 
lean_del_object(v___x_165_);
v_val_171_ = lean_ctor_get(v_a_163_, 0);
lean_inc(v_val_171_);
lean_dec_ref_known(v_a_163_, 1);
if (v_heqProofs_104_ == 0)
{
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v___y_173_ = v___y_45_;
v___y_174_ = v___y_46_;
v___y_175_ = v___y_47_;
v___y_176_ = v___y_48_;
v___y_177_ = v___y_49_;
v___y_178_ = v___y_50_;
v___y_179_ = v___y_51_;
v___y_180_ = v___y_52_;
v___y_181_ = v___y_53_;
v___y_182_ = v___y_54_;
goto v___jp_172_;
}
else
{
lean_object* v___x_232_; 
lean_inc_ref(v_self_102_);
lean_inc(v___x_96_);
v___x_232_ = l_Lean_Meta_Grind_hasSameType(v___x_96_, v_self_102_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_232_) == 0)
{
lean_object* v_a_233_; uint8_t v___x_234_; 
v_a_233_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_a_233_);
lean_dec_ref_known(v___x_232_, 1);
v___x_234_ = lean_unbox(v_a_233_);
lean_dec(v_a_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; 
lean_dec(v_val_171_);
lean_dec_ref(v_e_41_);
v___x_235_ = l_Lean_Meta_Grind_getGeneration___redArg(v___x_96_, v___y_45_);
if (lean_obj_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; lean_object* v___x_237_; 
v_a_236_ = lean_ctor_get(v___x_235_, 0);
lean_inc(v_a_236_);
lean_dec_ref_known(v___x_235_, 1);
v___x_237_ = l_Lean_Meta_Grind_getGeneration___redArg(v_self_102_, v___y_45_);
if (lean_obj_tag(v___x_237_) == 0)
{
lean_object* v_a_238_; lean_object* v___y_240_; uint8_t v___x_301_; 
v_a_238_ = lean_ctor_get(v___x_237_, 0);
lean_inc(v_a_238_);
lean_dec_ref_known(v___x_237_, 1);
v___x_301_ = lean_nat_dec_le(v_a_236_, v_a_238_);
if (v___x_301_ == 0)
{
lean_dec(v_a_238_);
v___y_240_ = v_a_236_;
goto v___jp_239_;
}
else
{
lean_dec(v_a_236_);
v___y_240_ = v_a_238_;
goto v___jp_239_;
}
v___jp_239_:
{
lean_object* v___x_241_; 
lean_inc(v___y_54_);
lean_inc_ref(v___y_53_);
lean_inc(v___y_52_);
lean_inc_ref(v___y_51_);
lean_inc(v___x_96_);
v___x_241_ = lean_infer_type(v___x_96_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_241_) == 0)
{
lean_object* v_a_242_; lean_object* v___x_243_; 
v_a_242_ = lean_ctor_get(v___x_241_, 0);
lean_inc(v_a_242_);
lean_dec_ref_known(v___x_241_, 1);
v___x_243_ = l_Lean_Meta_whnfD(v_a_242_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_243_) == 0)
{
lean_object* v_a_244_; lean_object* v___x_245_; 
v_a_244_ = lean_ctor_get(v___x_243_, 0);
lean_inc(v_a_244_);
lean_dec_ref_known(v___x_243_, 1);
lean_inc(v___y_54_);
lean_inc_ref(v___y_53_);
lean_inc(v___y_52_);
lean_inc_ref(v___y_51_);
lean_inc_ref(v_self_102_);
v___x_245_ = lean_infer_type(v_self_102_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_245_) == 0)
{
lean_object* v_a_246_; lean_object* v___x_247_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_a_246_);
lean_dec_ref_known(v___x_245_, 1);
v___x_247_ = l_Lean_Meta_whnfD(v_a_246_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_247_) == 0)
{
lean_object* v_a_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_268_; 
v_a_248_ = lean_ctor_get(v___x_247_, 0);
v_isSharedCheck_268_ = !lean_is_exclusive(v___x_247_);
if (v_isSharedCheck_268_ == 0)
{
v___x_250_ = v___x_247_;
v_isShared_251_ = v_isSharedCheck_268_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_a_248_);
lean_dec(v___x_247_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_268_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_name_252_; uint8_t v___x_253_; 
v_name_252_ = lean_ctor_get(v_toConstantVal_83_, 0);
lean_inc(v_name_252_);
lean_dec_ref(v_toConstantVal_83_);
lean_inc(v___x_87_);
v___x_253_ = l_Lean_Expr_isAppOfArity(v_a_244_, v_name_252_, v___x_87_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v___x_255_; 
lean_dec(v_name_252_);
lean_del_object(v___x_250_);
lean_dec(v_a_248_);
lean_dec(v_a_244_);
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v___x_254_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__4, &l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__4_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__4);
v___x_255_ = l_panic___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__0(v___x_254_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
return v___x_255_;
}
else
{
uint8_t v___x_256_; 
v___x_256_ = l_Lean_Expr_isAppOfArity(v_a_248_, v_name_252_, v___x_87_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; lean_object* v___x_259_; 
lean_dec(v_name_252_);
lean_dec(v_a_248_);
lean_dec(v_a_244_);
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v___x_257_ = lean_box(0);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 0, v___x_257_);
v___x_259_ = v___x_250_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_257_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v_env_265_; uint8_t v___x_266_; 
lean_del_object(v___x_250_);
v___x_261_ = l_Lean_Expr_getAppFn(v_a_244_);
v___x_262_ = l_Lean_Expr_constLevels_x21(v___x_261_);
lean_dec_ref(v___x_261_);
v___x_263_ = l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(v_name_252_);
v___x_264_ = lean_st_ref_get(v___y_54_);
v_env_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc_ref(v_env_265_);
lean_dec(v___x_264_);
v___x_266_ = l_Lean_Environment_containsOnBranch(v_env_265_, v___x_263_);
lean_dec_ref(v_env_265_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; 
lean_inc(v___x_263_);
v___x_267_ = l_Lean_executeReservedNameAction(v___x_263_, v___y_53_, v___y_54_);
if (lean_obj_tag(v___x_267_) == 0)
{
lean_dec_ref_known(v___x_267_, 1);
v___y_106_ = v_a_244_;
v___y_107_ = v___x_263_;
v___y_108_ = v___y_240_;
v___y_109_ = v___x_262_;
v___y_110_ = v_a_248_;
v___y_111_ = v___y_45_;
v___y_112_ = v___y_47_;
v___y_113_ = v___y_51_;
v___y_114_ = v___y_52_;
v___y_115_ = v___y_53_;
v___y_116_ = v___y_54_;
goto v___jp_105_;
}
else
{
lean_dec(v___x_263_);
lean_dec(v___x_262_);
lean_dec(v_a_248_);
lean_dec(v_a_244_);
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
return v___x_267_;
}
}
else
{
v___y_106_ = v_a_244_;
v___y_107_ = v___x_263_;
v___y_108_ = v___y_240_;
v___y_109_ = v___x_262_;
v___y_110_ = v_a_248_;
v___y_111_ = v___y_45_;
v___y_112_ = v___y_47_;
v___y_113_ = v___y_51_;
v___y_114_ = v___y_52_;
v___y_115_ = v___y_53_;
v___y_116_ = v___y_54_;
goto v___jp_105_;
}
}
}
}
}
else
{
lean_object* v_a_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_276_; 
lean_dec(v_a_244_);
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_269_ = lean_ctor_get(v___x_247_, 0);
v_isSharedCheck_276_ = !lean_is_exclusive(v___x_247_);
if (v_isSharedCheck_276_ == 0)
{
v___x_271_ = v___x_247_;
v_isShared_272_ = v_isSharedCheck_276_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_a_269_);
lean_dec(v___x_247_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_276_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_274_; 
if (v_isShared_272_ == 0)
{
v___x_274_ = v___x_271_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v_a_269_);
v___x_274_ = v_reuseFailAlloc_275_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
return v___x_274_;
}
}
}
}
else
{
lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_284_; 
lean_dec(v_a_244_);
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_277_ = lean_ctor_get(v___x_245_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_284_ == 0)
{
v___x_279_ = v___x_245_;
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_dec(v___x_245_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_282_; 
if (v_isShared_280_ == 0)
{
v___x_282_ = v___x_279_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_a_277_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
else
{
lean_object* v_a_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_292_; 
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_285_ = lean_ctor_get(v___x_243_, 0);
v_isSharedCheck_292_ = !lean_is_exclusive(v___x_243_);
if (v_isSharedCheck_292_ == 0)
{
v___x_287_ = v___x_243_;
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_a_285_);
lean_dec(v___x_243_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_290_; 
if (v_isShared_288_ == 0)
{
v___x_290_ = v___x_287_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v_a_285_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
}
else
{
lean_object* v_a_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_300_; 
lean_dec(v___y_240_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_293_ = lean_ctor_get(v___x_241_, 0);
v_isSharedCheck_300_ = !lean_is_exclusive(v___x_241_);
if (v_isSharedCheck_300_ == 0)
{
v___x_295_ = v___x_241_;
v_isShared_296_ = v_isSharedCheck_300_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_a_293_);
lean_dec(v___x_241_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_300_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_298_; 
if (v_isShared_296_ == 0)
{
v___x_298_ = v___x_295_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_a_293_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
}
}
else
{
lean_object* v_a_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_309_; 
lean_dec(v_a_236_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_302_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_309_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_309_ == 0)
{
v___x_304_ = v___x_237_;
v_isShared_305_ = v_isSharedCheck_309_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_a_302_);
lean_dec(v___x_237_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_309_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
lean_object* v___x_307_; 
if (v_isShared_305_ == 0)
{
v___x_307_ = v___x_304_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_a_302_);
v___x_307_ = v_reuseFailAlloc_308_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
return v___x_307_;
}
}
}
}
else
{
lean_object* v_a_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_317_; 
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_310_ = lean_ctor_get(v___x_235_, 0);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_317_ == 0)
{
v___x_312_ = v___x_235_;
v_isShared_313_ = v_isSharedCheck_317_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_a_310_);
lean_dec(v___x_235_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_317_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_315_; 
if (v_isShared_313_ == 0)
{
v___x_315_ = v___x_312_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_a_310_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
}
}
}
}
else
{
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v___y_173_ = v___y_45_;
v___y_174_ = v___y_46_;
v___y_175_ = v___y_47_;
v___y_176_ = v___y_48_;
v___y_177_ = v___y_49_;
v___y_178_ = v___y_50_;
v___y_179_ = v___y_51_;
v___y_180_ = v___y_52_;
v___y_181_ = v___y_53_;
v___y_182_ = v___y_54_;
goto v___jp_172_;
}
}
else
{
lean_object* v_a_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_325_; 
lean_dec(v_val_171_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
lean_dec_ref(v_e_41_);
v_a_318_ = lean_ctor_get(v___x_232_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v___x_232_);
if (v_isSharedCheck_325_ == 0)
{
v___x_320_ = v___x_232_;
v_isShared_321_ = v_isSharedCheck_325_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_a_318_);
lean_dec(v___x_232_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_325_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_323_; 
if (v_isShared_321_ == 0)
{
v___x_323_ = v___x_320_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_a_318_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
v___jp_172_:
{
lean_object* v_cidx_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v_cidx_183_ = lean_ctor_get(v_val_171_, 2);
lean_inc(v_cidx_183_);
lean_dec(v_val_171_);
v___x_184_ = l_Lean_mkNatLit(v_cidx_183_);
v___x_185_ = l_Lean_Meta_Sym_shareCommon(v___x_184_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
if (lean_obj_tag(v___x_185_) == 0)
{
lean_object* v_a_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v_a_186_ = lean_ctor_get(v___x_185_, 0);
lean_inc_n(v_a_186_, 2);
lean_dec_ref_known(v___x_185_, 1);
v___x_187_ = lean_unsigned_to_nat(0u);
v___x_188_ = lean_box(0);
lean_inc(v___y_182_);
lean_inc_ref(v___y_181_);
lean_inc(v___y_180_);
lean_inc_ref(v___y_179_);
lean_inc(v___y_178_);
lean_inc_ref(v___y_177_);
lean_inc(v___y_176_);
lean_inc_ref(v___y_175_);
lean_inc(v___y_174_);
lean_inc(v___y_173_);
v___x_189_ = lean_grind_internalize(v_a_186_, v___x_187_, v___x_188_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
if (lean_obj_tag(v___x_189_) == 0)
{
lean_object* v___x_190_; 
lean_dec_ref_known(v___x_189_, 1);
lean_inc(v___y_182_);
lean_inc_ref(v___y_181_);
lean_inc(v___y_180_);
lean_inc_ref(v___y_179_);
lean_inc(v___y_178_);
lean_inc_ref(v___y_177_);
lean_inc(v___y_176_);
lean_inc_ref(v___y_175_);
lean_inc(v___y_174_);
lean_inc(v___y_173_);
v___x_190_ = lean_grind_mk_eq_proof(v___x_96_, v_self_102_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
if (lean_obj_tag(v___x_190_) == 0)
{
lean_object* v_a_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v_a_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_a_191_);
lean_dec_ref_known(v___x_190_, 1);
v___x_192_ = l_Lean_Expr_appFn_x21(v_e_41_);
v___x_193_ = l_Lean_Meta_mkCongrArg(v___x_192_, v_a_191_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
if (lean_obj_tag(v___x_193_) == 0)
{
lean_object* v_a_194_; lean_object* v___x_195_; 
v_a_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc(v_a_194_);
lean_dec_ref_known(v___x_193_, 1);
lean_inc(v_a_186_);
lean_inc_ref(v_e_41_);
v___x_195_ = l_Lean_Meta_mkEq(v_e_41_, v_a_186_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
if (lean_obj_tag(v___x_195_) == 0)
{
lean_object* v_a_196_; lean_object* v___x_197_; uint8_t v___x_198_; lean_object* v___x_199_; 
v_a_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc(v_a_196_);
lean_dec_ref_known(v___x_195_, 1);
v___x_197_ = l_Lean_Meta_mkExpectedPropHint(v_a_194_, v_a_196_);
v___x_198_ = 0;
v___x_199_ = l_Lean_Meta_Grind_pushEqCore___redArg(v_e_41_, v_a_186_, v___x_197_, v___x_198_, v___y_173_, v___y_175_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
return v___x_199_;
}
else
{
lean_object* v_a_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_207_; 
lean_dec(v_a_194_);
lean_dec(v_a_186_);
lean_dec_ref(v_e_41_);
v_a_200_ = lean_ctor_get(v___x_195_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_207_ == 0)
{
v___x_202_ = v___x_195_;
v_isShared_203_ = v_isSharedCheck_207_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_a_200_);
lean_dec(v___x_195_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_207_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_205_; 
if (v_isShared_203_ == 0)
{
v___x_205_ = v___x_202_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_a_200_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
else
{
lean_object* v_a_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_215_; 
lean_dec(v_a_186_);
lean_dec_ref(v_e_41_);
v_a_208_ = lean_ctor_get(v___x_193_, 0);
v_isSharedCheck_215_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_215_ == 0)
{
v___x_210_ = v___x_193_;
v_isShared_211_ = v_isSharedCheck_215_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_a_208_);
lean_dec(v___x_193_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_215_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_213_; 
if (v_isShared_211_ == 0)
{
v___x_213_ = v___x_210_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_a_208_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
else
{
lean_object* v_a_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_223_; 
lean_dec(v_a_186_);
lean_dec_ref(v_e_41_);
v_a_216_ = lean_ctor_get(v___x_190_, 0);
v_isSharedCheck_223_ = !lean_is_exclusive(v___x_190_);
if (v_isSharedCheck_223_ == 0)
{
v___x_218_ = v___x_190_;
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_a_216_);
lean_dec(v___x_190_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_221_; 
if (v_isShared_219_ == 0)
{
v___x_221_ = v___x_218_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v_a_216_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
else
{
lean_dec(v_a_186_);
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec_ref(v_e_41_);
return v___x_189_;
}
}
else
{
lean_object* v_a_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_231_; 
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec_ref(v_e_41_);
v_a_224_ = lean_ctor_get(v___x_185_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v___x_185_);
if (v_isSharedCheck_231_ == 0)
{
v___x_226_ = v___x_185_;
v_isShared_227_ = v_isSharedCheck_231_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_a_224_);
lean_dec(v___x_185_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_231_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_229_; 
if (v_isShared_227_ == 0)
{
v___x_229_ = v___x_226_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_a_224_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_334_; 
lean_dec_ref(v_self_102_);
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
lean_dec_ref(v_e_41_);
v_a_327_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_334_ == 0)
{
v___x_329_ = v___x_162_;
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_dec(v___x_162_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_a_327_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
}
v___jp_105_:
{
lean_object* v___x_117_; lean_object* v_dummy_118_; lean_object* v_nargs_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v_nargs_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
lean_inc(v___y_107_);
v___x_117_ = l_Lean_mkConst(v___y_107_, v___y_109_);
v_dummy_118_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0, &l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0);
v_nargs_119_ = l_Lean_Expr_getAppNumArgs(v___y_106_);
lean_inc(v_nargs_119_);
v___x_120_ = lean_mk_array(v_nargs_119_, v_dummy_118_);
v___x_121_ = lean_nat_sub(v_nargs_119_, v___x_88_);
lean_dec(v_nargs_119_);
v___x_122_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___y_106_, v___x_120_, v___x_121_);
v___x_123_ = l_Lean_mkAppN(v___x_117_, v___x_122_);
lean_dec_ref(v___x_122_);
v___x_124_ = l_Lean_Expr_app___override(v___x_123_, v___x_96_);
v_nargs_125_ = l_Lean_Expr_getAppNumArgs(v___y_110_);
lean_inc(v_nargs_125_);
v___x_126_ = lean_mk_array(v_nargs_125_, v_dummy_118_);
v___x_127_ = lean_nat_sub(v_nargs_125_, v___x_88_);
lean_dec(v_nargs_125_);
v___x_128_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___y_110_, v___x_126_, v___x_127_);
v___x_129_ = l_Lean_mkAppN(v___x_124_, v___x_128_);
lean_dec_ref(v___x_128_);
v___x_130_ = l_Lean_Expr_app___override(v___x_129_, v_self_102_);
lean_inc(v___y_116_);
lean_inc_ref(v___y_115_);
lean_inc(v___y_114_);
lean_inc_ref(v___y_113_);
lean_inc_ref(v___x_130_);
v___x_131_ = lean_infer_type(v___x_130_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
if (lean_obj_tag(v___x_131_) == 0)
{
lean_object* v_a_132_; lean_object* v___x_134_; 
v_a_132_ = lean_ctor_get(v___x_131_, 0);
lean_inc(v_a_132_);
lean_dec_ref_known(v___x_131_, 1);
if (v_isShared_82_ == 0)
{
lean_ctor_set_tag(v___x_81_, 0);
lean_ctor_set(v___x_81_, 0, v___y_107_);
v___x_134_ = v___x_81_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v___y_107_);
v___x_134_ = v_reuseFailAlloc_149_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_136_; 
if (v_isShared_68_ == 0)
{
lean_ctor_set_tag(v___x_67_, 7);
lean_ctor_set(v___x_67_, 0, v___x_134_);
v___x_136_ = v___x_67_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_134_);
v___x_136_ = v_reuseFailAlloc_148_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = lean_box(1);
v___x_138_ = l_Lean_Meta_Grind_addNewRawFact___redArg(v___x_130_, v_a_132_, v___y_108_, v___x_136_, v___x_137_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
if (lean_obj_tag(v___x_138_) == 0)
{
lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_146_; 
v_isSharedCheck_146_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_146_ == 0)
{
lean_object* v_unused_147_; 
v_unused_147_ = lean_ctor_get(v___x_138_, 0);
lean_dec(v_unused_147_);
v___x_140_ = v___x_138_;
v_isShared_141_ = v_isSharedCheck_146_;
goto v_resetjp_139_;
}
else
{
lean_dec(v___x_138_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_146_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_142_; lean_object* v___x_144_; 
v___x_142_ = lean_box(0);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 0, v___x_142_);
v___x_144_ = v___x_140_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_142_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
}
else
{
return v___x_138_;
}
}
}
}
else
{
lean_object* v_a_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_157_; 
lean_dec_ref(v___x_130_);
lean_dec(v___y_108_);
lean_dec(v___y_107_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
v_a_150_ = lean_ctor_get(v___x_131_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_157_ == 0)
{
v___x_152_ = v___x_131_;
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_a_150_);
lean_dec(v___x_131_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_155_; 
if (v_isShared_153_ == 0)
{
v___x_155_ = v___x_152_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_a_150_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
}
else
{
lean_object* v_a_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_343_; 
lean_dec(v___x_96_);
lean_dec(v___x_87_);
lean_dec_ref(v_toConstantVal_83_);
lean_del_object(v___x_81_);
lean_del_object(v___x_67_);
lean_dec_ref(v_e_41_);
v_a_336_ = lean_ctor_get(v___x_97_, 0);
v_isSharedCheck_343_ = !lean_is_exclusive(v___x_97_);
if (v_isSharedCheck_343_ == 0)
{
v___x_338_ = v___x_97_;
v_isShared_339_ = v_isSharedCheck_343_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_a_336_);
lean_dec(v___x_97_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_343_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_341_; 
if (v_isShared_339_ == 0)
{
v___x_341_ = v___x_338_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v_a_336_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
lean_del_object(v___x_67_);
lean_dec_ref(v_x_43_);
lean_dec_ref(v_e_41_);
v_a_346_ = lean_ctor_get(v___x_70_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_70_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_70_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_dec(v___x_70_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___boxed(lean_object* v_e_355_, lean_object* v_x_356_, lean_object* v_x_357_, lean_object* v_x_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
v_res_370_ = l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1(v_e_355_, v_x_356_, v_x_357_, v_x_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
lean_dec(v___y_360_);
lean_dec(v___y_359_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp(lean_object* v_e_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_dummy_383_; lean_object* v_nargs_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_dummy_383_ = lean_obj_once(&l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0, &l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0_once, _init_l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1___closed__0);
v_nargs_384_ = l_Lean_Expr_getAppNumArgs(v_e_371_);
lean_inc(v_nargs_384_);
v___x_385_ = lean_mk_array(v_nargs_384_, v_dummy_383_);
v___x_386_ = lean_unsigned_to_nat(1u);
v___x_387_ = lean_nat_sub(v_nargs_384_, v___x_386_);
lean_dec(v_nargs_384_);
lean_inc_ref(v_e_371_);
v___x_388_ = l_Lean_Expr_withAppAux___at___00Lean_Meta_Grind_propagateCtorIdxUp_spec__1(v_e_371_, v_e_371_, v___x_385_, v___x_387_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCtorIdxUp___boxed(lean_object* v_e_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lean_Meta_Grind_propagateCtorIdxUp(v_e_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_);
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
lean_dec(v_a_391_);
lean_dec(v_a_390_);
return v_res_401_;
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
