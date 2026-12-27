// Lean compiler output
// Module: Lean.Meta.Match.MatcherApp.Basic
// Imports: public import Lean.Meta.Match.MatcherInfo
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
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_getConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
extern lean_object* l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_arity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getMotivePos(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
lean_object* l_Lean_Meta_getMatcherInfo_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_altNumParams(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Match.MatcherApp.Basic"};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.matchMatcherApp\?"};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__0(lean_object* v_toPure_1_, lean_object* v_____r_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_box(0);
v___x_4_ = lean_apply_2(v_toPure_1_, lean_box(0), v___x_3_);
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_8_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__2));
v___x_9_ = lean_unsigned_to_nat(53u);
v___x_10_ = lean_unsigned_to_nat(62u);
v___x_11_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__1));
v___x_12_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__0));
v___x_13_ = l_mkPanicMessageWithDecl(v___x_12_, v___x_11_, v___x_10_, v___x_9_, v___x_8_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1(lean_object* v_toPure_14_, lean_object* v___x_15_, lean_object* v_____x_16_){
_start:
{
if (lean_ptr_tag(v_____x_16_) == 6)
{
lean_object* v_val_17_; lean_object* v_numFields_18_; lean_object* v___x_19_; uint8_t v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v_val_17_ = lean_ctor_get(v_____x_16_, 0);
v_numFields_18_ = lean_ctor_get(v_val_17_, 4);
v___x_19_ = lean_unsigned_to_nat(0u);
v___x_20_ = 0;
lean_inc(v_numFields_18_);
v___x_21_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_21_, 0, v_numFields_18_);
lean_ctor_set(v___x_21_, 1, v___x_19_);
lean_ctor_set_uint8(v___x_21_, sizeof(void*)*2, v___x_20_);
v___x_22_ = lean_apply_2(v_toPure_14_, lean_box(0), v___x_21_);
return v___x_22_;
}
else
{
lean_object* v___x_23_; lean_object* v___x_24_; 
lean_dec(v_toPure_14_);
v___x_23_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__3, &l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__3_once, _init_l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___closed__3);
v___x_24_ = l_panic___redArg(v___x_15_, v___x_23_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___boxed(lean_object* v_toPure_25_, lean_object* v___x_26_, lean_object* v_____x_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1(v_toPure_25_, v___x_26_, v_____x_27_);
lean_dec_ref(v_____x_27_);
lean_dec(v___x_26_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__2(lean_object* v_inst_29_, lean_object* v_inst_30_, lean_object* v_inst_31_, lean_object* v_toBind_32_, lean_object* v___f_33_, lean_object* v_ctor_34_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = l_Lean_getConstInfo___redArg(v_inst_29_, v_inst_30_, v_inst_31_, v_ctor_34_);
v___x_36_ = lean_apply_4(v_toBind_32_, lean_box(0), lean_box(0), v___x_35_, v___f_33_);
return v___x_36_;
}
}
static lean_object* _init_l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_37_ = lean_box(0);
v___x_38_ = lean_unsigned_to_nat(16u);
v___x_39_ = lean_mk_array(v___x_38_, v___x_37_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3(lean_object* v_params_40_, lean_object* v_discrs_41_, lean_object* v___x_42_, lean_object* v___y_43_, lean_object* v_discrInfos_44_, lean_object* v_us_45_, lean_object* v_alts_46_, lean_object* v___x_47_, lean_object* v_declName_48_, lean_object* v_motive_49_, lean_object* v_toPure_50_, lean_object* v_altInfos_51_){
_start:
{
lean_object* v_start_52_; lean_object* v_stop_53_; lean_object* v_start_54_; lean_object* v_stop_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v_start_52_ = lean_ctor_get(v_params_40_, 1);
v_stop_53_ = lean_ctor_get(v_params_40_, 2);
v_start_54_ = lean_ctor_get(v_discrs_41_, 1);
v_stop_55_ = lean_ctor_get(v_discrs_41_, 2);
v___x_56_ = lean_nat_sub(v_stop_53_, v_start_52_);
v___x_57_ = lean_nat_sub(v_stop_55_, v_start_54_);
v___x_58_ = lean_obj_once(&l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3___closed__0, &l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3___closed__0_once, _init_l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3___closed__0);
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_42_);
lean_ctor_set(v___x_59_, 1, v___x_58_);
v___x_60_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_60_, 0, v___x_56_);
lean_ctor_set(v___x_60_, 1, v___x_57_);
lean_ctor_set(v___x_60_, 2, v_altInfos_51_);
lean_ctor_set(v___x_60_, 3, v___y_43_);
lean_ctor_set(v___x_60_, 4, v_discrInfos_44_);
lean_ctor_set(v___x_60_, 5, v___x_59_);
v___x_61_ = lean_array_mk(v_us_45_);
v___x_62_ = l_Subarray_copy___redArg(v_params_40_);
v___x_63_ = l_Subarray_copy___redArg(v_discrs_41_);
v___x_64_ = l_Subarray_copy___redArg(v_alts_46_);
v___x_65_ = l_Subarray_copy___redArg(v___x_47_);
v___x_66_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_66_, 0, v___x_60_);
lean_ctor_set(v___x_66_, 1, v_declName_48_);
lean_ctor_set(v___x_66_, 2, v___x_61_);
lean_ctor_set(v___x_66_, 3, v___x_62_);
lean_ctor_set(v___x_66_, 4, v_motive_49_);
lean_ctor_set(v___x_66_, 5, v___x_63_);
lean_ctor_set(v___x_66_, 6, v___x_64_);
lean_ctor_set(v___x_66_, 7, v___x_65_);
v___x_67_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
v___x_68_ = lean_apply_2(v_toPure_50_, lean_box(0), v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4(lean_object* v_e_71_, lean_object* v_toPure_72_, lean_object* v___x_73_, lean_object* v_us_74_, lean_object* v_declName_75_, lean_object* v_inst_76_, lean_object* v___f_77_, lean_object* v_toBind_78_, lean_object* v_____x_79_){
_start:
{
if (lean_ptr_tag(v_____x_79_) == 5)
{
lean_object* v_val_80_; lean_object* v_toConstantVal_81_; lean_object* v_numParams_82_; lean_object* v_numIndices_83_; lean_object* v_ctors_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v_val_80_ = lean_ctor_get(v_____x_79_, 0);
lean_inc_ref(v_val_80_);
lean_dec_ref_known(v_____x_79_, 1);
v_toConstantVal_81_ = lean_ctor_get(v_val_80_, 0);
lean_inc_ref(v_toConstantVal_81_);
v_numParams_82_ = lean_ctor_get(v_val_80_, 1);
lean_inc(v_numParams_82_);
v_numIndices_83_ = lean_ctor_get(v_val_80_, 2);
lean_inc(v_numIndices_83_);
v_ctors_84_ = lean_ctor_get(v_val_80_, 4);
lean_inc(v_ctors_84_);
v___x_85_ = l_Lean_Expr_getAppNumArgs(v_e_71_);
v___x_86_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_85_, v_e_71_);
lean_dec(v___x_85_);
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_add(v_numParams_82_, v___x_87_);
v___x_89_ = lean_nat_add(v___x_88_, v_numIndices_83_);
v___x_90_ = lean_nat_add(v___x_89_, v___x_87_);
lean_dec(v___x_89_);
v___x_91_ = l_Lean_InductiveVal_numCtors(v_val_80_);
lean_dec_ref(v_val_80_);
v___x_92_ = lean_nat_add(v___x_90_, v___x_91_);
lean_dec(v___x_91_);
v___x_93_ = lean_array_get_size(v___x_86_);
v___x_94_ = lean_nat_dec_le(v___x_92_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; lean_object* v___x_96_; 
lean_dec(v___x_92_);
lean_dec(v___x_90_);
lean_dec(v___x_88_);
lean_dec_ref(v___x_86_);
lean_dec(v_ctors_84_);
lean_dec(v_numIndices_83_);
lean_dec(v_numParams_82_);
lean_dec_ref(v_toConstantVal_81_);
lean_dec(v_toBind_78_);
lean_dec(v___f_77_);
lean_dec_ref(v_inst_76_);
lean_dec(v_declName_75_);
lean_dec(v_us_74_);
v___x_95_ = lean_box(0);
v___x_96_ = lean_apply_2(v_toPure_72_, lean_box(0), v___x_95_);
return v___x_96_;
}
else
{
lean_object* v___x_97_; lean_object* v_params_98_; lean_object* v_motive_99_; lean_object* v_discrs_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v_discrInfos_103_; lean_object* v_alts_104_; lean_object* v___y_106_; lean_object* v___y_107_; lean_object* v_lower_115_; lean_object* v_upper_116_; uint8_t v___x_123_; 
v___x_97_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_82_);
lean_inc_ref_n(v___x_86_, 3);
v_params_98_ = l_Array_toSubarray___redArg(v___x_86_, v___x_97_, v_numParams_82_);
v_motive_99_ = lean_array_get(v___x_73_, v___x_86_, v_numParams_82_);
lean_dec(v_numParams_82_);
lean_inc(v___x_90_);
v_discrs_100_ = l_Array_toSubarray___redArg(v___x_86_, v___x_88_, v___x_90_);
v___x_101_ = lean_nat_add(v_numIndices_83_, v___x_87_);
lean_dec(v_numIndices_83_);
v___x_102_ = lean_box(0);
v_discrInfos_103_ = lean_mk_array(v___x_101_, v___x_102_);
lean_inc(v___x_92_);
v_alts_104_ = l_Array_toSubarray___redArg(v___x_86_, v___x_90_, v___x_92_);
v___x_123_ = lean_nat_dec_le(v___x_92_, v___x_97_);
if (v___x_123_ == 0)
{
v_lower_115_ = v___x_92_;
v_upper_116_ = v___x_93_;
goto v___jp_114_;
}
else
{
lean_dec(v___x_92_);
v_lower_115_ = v___x_97_;
v_upper_116_ = v___x_93_;
goto v___jp_114_;
}
v___jp_105_:
{
lean_object* v___f_108_; lean_object* v___x_109_; size_t v_sz_110_; size_t v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___f_108_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__3), 12, 11);
lean_closure_set(v___f_108_, 0, v_params_98_);
lean_closure_set(v___f_108_, 1, v_discrs_100_);
lean_closure_set(v___f_108_, 2, v___x_97_);
lean_closure_set(v___f_108_, 3, v___y_107_);
lean_closure_set(v___f_108_, 4, v_discrInfos_103_);
lean_closure_set(v___f_108_, 5, v_us_74_);
lean_closure_set(v___f_108_, 6, v_alts_104_);
lean_closure_set(v___f_108_, 7, v___y_106_);
lean_closure_set(v___f_108_, 8, v_declName_75_);
lean_closure_set(v___f_108_, 9, v_motive_99_);
lean_closure_set(v___f_108_, 10, v_toPure_72_);
v___x_109_ = lean_array_mk(v_ctors_84_);
v_sz_110_ = lean_array_size(v___x_109_);
v___x_111_ = ((size_t)0ULL);
v___x_112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_76_, v___f_77_, v_sz_110_, v___x_111_, v___x_109_);
v___x_113_ = lean_apply_4(v_toBind_78_, lean_box(0), lean_box(0), v___x_112_, v___f_108_);
return v___x_113_;
}
v___jp_114_:
{
lean_object* v_levelParams_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_levelParams_117_ = lean_ctor_get(v_toConstantVal_81_, 1);
lean_inc(v_levelParams_117_);
lean_dec_ref(v_toConstantVal_81_);
v___x_118_ = l_Array_toSubarray___redArg(v___x_86_, v_lower_115_, v_upper_116_);
v___x_119_ = l_List_lengthTR___redArg(v_levelParams_117_);
lean_dec(v_levelParams_117_);
v___x_120_ = l_List_lengthTR___redArg(v_us_74_);
v___x_121_ = lean_nat_dec_eq(v___x_119_, v___x_120_);
lean_dec(v___x_120_);
lean_dec(v___x_119_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; 
v___x_122_ = ((lean_object*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___closed__0));
v___y_106_ = v___x_118_;
v___y_107_ = v___x_122_;
goto v___jp_105_;
}
else
{
v___y_106_ = v___x_118_;
v___y_107_ = v___x_102_;
goto v___jp_105_;
}
}
}
}
else
{
lean_object* v___x_124_; lean_object* v___x_125_; 
lean_dec_ref(v_____x_79_);
lean_dec(v_toBind_78_);
lean_dec(v___f_77_);
lean_dec_ref(v_inst_76_);
lean_dec(v_declName_75_);
lean_dec(v_us_74_);
v___x_124_ = lean_box(0);
v___x_125_ = lean_apply_2(v_toPure_72_, lean_box(0), v___x_124_);
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___boxed(lean_object* v_e_126_, lean_object* v_toPure_127_, lean_object* v___x_128_, lean_object* v_us_129_, lean_object* v_declName_130_, lean_object* v_inst_131_, lean_object* v___f_132_, lean_object* v_toBind_133_, lean_object* v_____x_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4(v_e_126_, v_toPure_127_, v___x_128_, v_us_129_, v_declName_130_, v_inst_131_, v___f_132_, v_toBind_133_, v_____x_134_);
lean_dec_ref(v___x_128_);
lean_dec_ref(v_e_126_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__5(lean_object* v___f_136_, uint8_t v_alsoCasesOn_137_, lean_object* v_declName_138_, lean_object* v_inst_139_, lean_object* v_inst_140_, lean_object* v_inst_141_, lean_object* v_toBind_142_, lean_object* v___f_143_, lean_object* v_____do__lift_144_){
_start:
{
if (v_alsoCasesOn_137_ == 0)
{
lean_dec(v___f_143_);
lean_dec(v_toBind_142_);
lean_dec_ref(v_inst_141_);
lean_dec_ref(v_inst_140_);
lean_dec_ref(v_inst_139_);
lean_dec(v_declName_138_);
goto v___jp_145_;
}
else
{
uint8_t v___x_148_; 
lean_inc(v_declName_138_);
v___x_148_ = l_Lean_isCasesOnRecursor(v_____do__lift_144_, v_declName_138_);
if (v___x_148_ == 0)
{
lean_dec(v___f_143_);
lean_dec(v_toBind_142_);
lean_dec_ref(v_inst_141_);
lean_dec_ref(v_inst_140_);
lean_dec_ref(v_inst_139_);
lean_dec(v_declName_138_);
goto v___jp_145_;
}
else
{
lean_object* v_indName_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
lean_dec(v___f_136_);
v_indName_149_ = l_Lean_Name_getPrefix(v_declName_138_);
lean_dec(v_declName_138_);
v___x_150_ = l_Lean_getConstInfo___redArg(v_inst_139_, v_inst_140_, v_inst_141_, v_indName_149_);
v___x_151_ = lean_apply_4(v_toBind_142_, lean_box(0), lean_box(0), v___x_150_, v___f_143_);
return v___x_151_;
}
}
v___jp_145_:
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_box(0);
v___x_147_ = lean_apply_1(v___f_136_, v___x_146_);
return v___x_147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__5___boxed(lean_object* v___f_152_, lean_object* v_alsoCasesOn_153_, lean_object* v_declName_154_, lean_object* v_inst_155_, lean_object* v_inst_156_, lean_object* v_inst_157_, lean_object* v_toBind_158_, lean_object* v___f_159_, lean_object* v_____do__lift_160_){
_start:
{
uint8_t v_alsoCasesOn_boxed_161_; lean_object* v_res_162_; 
v_alsoCasesOn_boxed_161_ = lean_unbox(v_alsoCasesOn_153_);
v_res_162_ = l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__5(v___f_152_, v_alsoCasesOn_boxed_161_, v_declName_154_, v_inst_155_, v_inst_156_, v_inst_157_, v_toBind_158_, v___f_159_, v_____do__lift_160_);
lean_dec_ref(v_____do__lift_160_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__6(lean_object* v_e_163_, lean_object* v_us_164_, lean_object* v___x_165_, lean_object* v_declName_166_, lean_object* v_toPure_167_, lean_object* v_inst_168_, lean_object* v_toBind_169_, lean_object* v___f_170_, lean_object* v_____do__lift_171_){
_start:
{
if (lean_obj_tag(v_____do__lift_171_) == 1)
{
lean_object* v_val_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_206_; 
lean_dec(v___f_170_);
lean_dec(v_toBind_169_);
lean_dec_ref(v_inst_168_);
v_val_172_ = lean_ctor_get(v_____do__lift_171_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v_____do__lift_171_);
if (v_isSharedCheck_206_ == 0)
{
v___x_174_ = v_____do__lift_171_;
v_isShared_175_ = v_isSharedCheck_206_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_val_172_);
lean_dec(v_____do__lift_171_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_206_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_176_ = l_Lean_Expr_getAppNumArgs(v_e_163_);
v___x_177_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_176_, v_e_163_);
lean_dec(v___x_176_);
v___x_178_ = lean_array_get_size(v___x_177_);
v___x_179_ = l_Lean_Meta_Match_MatcherInfo_arity(v_val_172_);
v___x_180_ = lean_nat_dec_lt(v___x_178_, v___x_179_);
lean_dec(v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v_numParams_181_; lean_object* v_numDiscrs_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_201_; 
v_numParams_181_ = lean_ctor_get(v_val_172_, 0);
v_numDiscrs_182_ = lean_ctor_get(v_val_172_, 1);
v___x_183_ = lean_array_mk(v_us_164_);
v___x_184_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_181_);
v___x_185_ = l_Array_extract___redArg(v___x_177_, v___x_184_, v_numParams_181_);
v___x_186_ = l_Lean_Meta_Match_MatcherInfo_getMotivePos(v_val_172_);
v___x_187_ = lean_array_get(v___x_165_, v___x_177_, v___x_186_);
lean_dec(v___x_186_);
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v_numParams_181_, v___x_188_);
v___x_190_ = lean_nat_add(v___x_189_, v_numDiscrs_182_);
lean_inc(v___x_190_);
lean_inc_ref_n(v___x_177_, 2);
v___x_191_ = l_Array_toSubarray___redArg(v___x_177_, v___x_189_, v___x_190_);
v___x_192_ = l_Subarray_copy___redArg(v___x_191_);
v___x_193_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_172_);
v___x_194_ = lean_nat_add(v___x_190_, v___x_193_);
lean_dec(v___x_193_);
lean_inc(v___x_194_);
v___x_195_ = l_Array_toSubarray___redArg(v___x_177_, v___x_190_, v___x_194_);
v___x_196_ = l_Subarray_copy___redArg(v___x_195_);
v___x_197_ = l_Array_toSubarray___redArg(v___x_177_, v___x_194_, v___x_178_);
v___x_198_ = l_Subarray_copy___redArg(v___x_197_);
v___x_199_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_199_, 0, v_val_172_);
lean_ctor_set(v___x_199_, 1, v_declName_166_);
lean_ctor_set(v___x_199_, 2, v___x_183_);
lean_ctor_set(v___x_199_, 3, v___x_185_);
lean_ctor_set(v___x_199_, 4, v___x_187_);
lean_ctor_set(v___x_199_, 5, v___x_192_);
lean_ctor_set(v___x_199_, 6, v___x_196_);
lean_ctor_set(v___x_199_, 7, v___x_198_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 0, v___x_199_);
v___x_201_ = v___x_174_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_199_);
v___x_201_ = v_reuseFailAlloc_203_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_202_; 
v___x_202_ = lean_apply_2(v_toPure_167_, lean_box(0), v___x_201_);
return v___x_202_;
}
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; 
lean_dec_ref(v___x_177_);
lean_del_object(v___x_174_);
lean_dec(v_val_172_);
lean_dec(v_declName_166_);
lean_dec(v_us_164_);
v___x_204_ = lean_box(0);
v___x_205_ = lean_apply_2(v_toPure_167_, lean_box(0), v___x_204_);
return v___x_205_;
}
}
}
else
{
lean_object* v_getEnv_207_; lean_object* v___x_208_; 
lean_dec(v_____do__lift_171_);
lean_dec(v_toPure_167_);
lean_dec(v_declName_166_);
lean_dec(v_us_164_);
v_getEnv_207_ = lean_ctor_get(v_inst_168_, 0);
lean_inc(v_getEnv_207_);
lean_dec_ref(v_inst_168_);
v___x_208_ = lean_apply_4(v_toBind_169_, lean_box(0), lean_box(0), v_getEnv_207_, v___f_170_);
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__6___boxed(lean_object* v_e_209_, lean_object* v_us_210_, lean_object* v___x_211_, lean_object* v_declName_212_, lean_object* v_toPure_213_, lean_object* v_inst_214_, lean_object* v_toBind_215_, lean_object* v___f_216_, lean_object* v_____do__lift_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__6(v_e_209_, v_us_210_, v___x_211_, v_declName_212_, v_toPure_213_, v_inst_214_, v_toBind_215_, v___f_216_, v_____do__lift_217_);
lean_dec_ref(v___x_211_);
lean_dec_ref(v_e_209_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg(lean_object* v_inst_219_, lean_object* v_inst_220_, lean_object* v_inst_221_, lean_object* v_e_222_, uint8_t v_alsoCasesOn_223_){
_start:
{
lean_object* v_toApplicative_224_; lean_object* v_toBind_225_; lean_object* v_toPure_226_; uint8_t v___x_227_; 
v_toApplicative_224_ = lean_ctor_get(v_inst_219_, 0);
v_toBind_225_ = lean_ctor_get(v_inst_219_, 1);
lean_inc(v_toBind_225_);
v_toPure_226_ = lean_ctor_get(v_toApplicative_224_, 1);
v___x_227_ = l_Lean_Expr_isApp(v_e_222_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; 
lean_inc(v_toPure_226_);
lean_dec(v_toBind_225_);
lean_dec_ref(v_e_222_);
lean_dec_ref(v_inst_221_);
lean_dec_ref(v_inst_220_);
lean_dec_ref(v_inst_219_);
v___x_228_ = lean_box(0);
v___x_229_ = lean_apply_2(v_toPure_226_, lean_box(0), v___x_228_);
return v___x_229_;
}
else
{
lean_object* v___f_230_; lean_object* v___x_231_; 
lean_inc(v_toPure_226_);
v___f_230_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_230_, 0, v_toPure_226_);
v___x_231_ = l_Lean_Expr_getAppFn(v_e_222_);
if (lean_ptr_tag(v___x_231_) == 4)
{
lean_object* v_declName_232_; lean_object* v_us_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___f_237_; lean_object* v___f_238_; lean_object* v___f_239_; lean_object* v___x_240_; lean_object* v___f_241_; lean_object* v___f_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v_declName_232_ = lean_ctor_get(v___x_231_, 0);
lean_inc_n(v_declName_232_, 4);
v_us_233_ = lean_ctor_get(v___x_231_, 1);
lean_inc_n(v_us_233_, 2);
lean_dec_ref_known(v___x_231_, 2);
v___x_234_ = l_Lean_instInhabitedExpr;
v___x_235_ = l_Lean_Meta_Match_instInhabitedAltParamInfo_default;
lean_inc_ref_n(v_inst_219_, 4);
v___x_236_ = l_instInhabitedOfMonad___redArg(v_inst_219_, v___x_235_);
lean_inc_n(v_toPure_226_, 3);
v___f_237_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_237_, 0, v_toPure_226_);
lean_closure_set(v___f_237_, 1, v___x_236_);
lean_inc_n(v_toBind_225_, 4);
lean_inc_ref(v_inst_221_);
lean_inc_ref_n(v_inst_220_, 3);
v___f_238_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__2), 6, 5);
lean_closure_set(v___f_238_, 0, v_inst_219_);
lean_closure_set(v___f_238_, 1, v_inst_220_);
lean_closure_set(v___f_238_, 2, v_inst_221_);
lean_closure_set(v___f_238_, 3, v_toBind_225_);
lean_closure_set(v___f_238_, 4, v___f_237_);
lean_inc_ref(v_e_222_);
v___f_239_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_239_, 0, v_e_222_);
lean_closure_set(v___f_239_, 1, v_toPure_226_);
lean_closure_set(v___f_239_, 2, v___x_234_);
lean_closure_set(v___f_239_, 3, v_us_233_);
lean_closure_set(v___f_239_, 4, v_declName_232_);
lean_closure_set(v___f_239_, 5, v_inst_219_);
lean_closure_set(v___f_239_, 6, v___f_238_);
lean_closure_set(v___f_239_, 7, v_toBind_225_);
v___x_240_ = lean_box(v_alsoCasesOn_223_);
v___f_241_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_241_, 0, v___f_230_);
lean_closure_set(v___f_241_, 1, v___x_240_);
lean_closure_set(v___f_241_, 2, v_declName_232_);
lean_closure_set(v___f_241_, 3, v_inst_219_);
lean_closure_set(v___f_241_, 4, v_inst_220_);
lean_closure_set(v___f_241_, 5, v_inst_221_);
lean_closure_set(v___f_241_, 6, v_toBind_225_);
lean_closure_set(v___f_241_, 7, v___f_239_);
v___f_242_ = lean_alloc_closure((void*)(l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__6___boxed), 9, 8);
lean_closure_set(v___f_242_, 0, v_e_222_);
lean_closure_set(v___f_242_, 1, v_us_233_);
lean_closure_set(v___f_242_, 2, v___x_234_);
lean_closure_set(v___f_242_, 3, v_declName_232_);
lean_closure_set(v___f_242_, 4, v_toPure_226_);
lean_closure_set(v___f_242_, 5, v_inst_220_);
lean_closure_set(v___f_242_, 6, v_toBind_225_);
lean_closure_set(v___f_242_, 7, v___f_241_);
v___x_243_ = l_Lean_Meta_getMatcherInfo_x3f___redArg(v_inst_219_, v_inst_220_, v_declName_232_);
v___x_244_ = lean_apply_4(v_toBind_225_, lean_box(0), lean_box(0), v___x_243_, v___f_242_);
return v___x_244_;
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; 
lean_inc(v_toPure_226_);
lean_dec_ref(v___x_231_);
lean_dec_ref(v___f_230_);
lean_dec(v_toBind_225_);
lean_dec_ref(v_e_222_);
lean_dec_ref(v_inst_221_);
lean_dec_ref(v_inst_220_);
lean_dec_ref(v_inst_219_);
v___x_245_ = lean_box(0);
v___x_246_ = l_Lean_Meta_matchMatcherApp_x3f___redArg___lam__0(v_toPure_226_, v___x_245_);
return v___x_246_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___redArg___boxed(lean_object* v_inst_247_, lean_object* v_inst_248_, lean_object* v_inst_249_, lean_object* v_e_250_, lean_object* v_alsoCasesOn_251_){
_start:
{
uint8_t v_alsoCasesOn_boxed_252_; lean_object* v_res_253_; 
v_alsoCasesOn_boxed_252_ = lean_unbox(v_alsoCasesOn_251_);
v_res_253_ = l_Lean_Meta_matchMatcherApp_x3f___redArg(v_inst_247_, v_inst_248_, v_inst_249_, v_e_250_, v_alsoCasesOn_boxed_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f(lean_object* v_m_254_, lean_object* v_inst_255_, lean_object* v_inst_256_, lean_object* v_inst_257_, lean_object* v_e_258_, uint8_t v_alsoCasesOn_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_Meta_matchMatcherApp_x3f___redArg(v_inst_255_, v_inst_256_, v_inst_257_, v_e_258_, v_alsoCasesOn_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchMatcherApp_x3f___boxed(lean_object* v_m_261_, lean_object* v_inst_262_, lean_object* v_inst_263_, lean_object* v_inst_264_, lean_object* v_e_265_, lean_object* v_alsoCasesOn_266_){
_start:
{
uint8_t v_alsoCasesOn_boxed_267_; lean_object* v_res_268_; 
v_alsoCasesOn_boxed_267_ = lean_unbox(v_alsoCasesOn_266_);
v_res_268_ = l_Lean_Meta_matchMatcherApp_x3f(v_m_261_, v_inst_262_, v_inst_263_, v_inst_264_, v_e_265_, v_alsoCasesOn_boxed_267_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object* v_matcherApp_269_){
_start:
{
lean_object* v_toMatcherInfo_270_; lean_object* v___x_271_; 
v_toMatcherInfo_270_ = lean_ctor_get(v_matcherApp_269_, 0);
lean_inc_ref(v_toMatcherInfo_270_);
lean_dec_ref(v_matcherApp_269_);
v___x_271_ = l_Lean_Meta_Match_MatcherInfo_altNumParams(v_toMatcherInfo_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object* v_matcherApp_272_){
_start:
{
lean_object* v_matcherName_273_; lean_object* v_matcherLevels_274_; lean_object* v_params_275_; lean_object* v_motive_276_; lean_object* v_discrs_277_; lean_object* v_alts_278_; lean_object* v_remaining_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v_result_282_; lean_object* v_result_283_; lean_object* v_result_284_; lean_object* v_result_285_; lean_object* v___x_286_; 
v_matcherName_273_ = lean_ctor_get(v_matcherApp_272_, 1);
lean_inc(v_matcherName_273_);
v_matcherLevels_274_ = lean_ctor_get(v_matcherApp_272_, 2);
lean_inc_ref(v_matcherLevels_274_);
v_params_275_ = lean_ctor_get(v_matcherApp_272_, 3);
lean_inc_ref(v_params_275_);
v_motive_276_ = lean_ctor_get(v_matcherApp_272_, 4);
lean_inc_ref(v_motive_276_);
v_discrs_277_ = lean_ctor_get(v_matcherApp_272_, 5);
lean_inc_ref(v_discrs_277_);
v_alts_278_ = lean_ctor_get(v_matcherApp_272_, 6);
lean_inc_ref(v_alts_278_);
v_remaining_279_ = lean_ctor_get(v_matcherApp_272_, 7);
lean_inc_ref(v_remaining_279_);
lean_dec_ref(v_matcherApp_272_);
v___x_280_ = lean_array_to_list(v_matcherLevels_274_);
v___x_281_ = l_Lean_mkConst(v_matcherName_273_, v___x_280_);
v_result_282_ = l_Lean_mkAppN(v___x_281_, v_params_275_);
lean_dec_ref(v_params_275_);
v_result_283_ = l_Lean_Expr_app___override(v_result_282_, v_motive_276_);
v_result_284_ = l_Lean_mkAppN(v_result_283_, v_discrs_277_);
lean_dec_ref(v_discrs_277_);
v_result_285_ = l_Lean_mkAppN(v_result_284_, v_alts_278_);
lean_dec_ref(v_alts_278_);
v___x_286_ = l_Lean_mkAppN(v_result_285_, v_remaining_279_);
lean_dec_ref(v_remaining_279_);
return v___x_286_;
}
}
lean_object* runtime_initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_MatcherApp_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_MatcherApp_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_MatcherApp_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherApp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_MatcherApp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_MatcherApp_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
