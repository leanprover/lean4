// Lean compiler output
// Module: Lean.Meta.Tactic.CasesOnStuckLHS
// Imports: public import Lean.Meta.Basic import Lean.ProjFns import Lean.Meta.Tactic.Cases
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_RecursorVal_getMajorIdx(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchEqHEqLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_casesOnStuckLHS_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_casesOnStuckLHS_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_casesOnStuckLHS___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "`casesOnStuckLHS` failed"};
static const lean_object* l_Lean_Meta_casesOnStuckLHS___closed__0 = (const lean_object*)&l_Lean_Meta_casesOnStuckLHS___closed__0_value;
static lean_once_cell_t l_Lean_Meta_casesOnStuckLHS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_casesOnStuckLHS___closed__1;
static const lean_array_object l_Lean_Meta_casesOnStuckLHS___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_casesOnStuckLHS___closed__2 = (const lean_object*)&l_Lean_Meta_casesOnStuckLHS___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_casesOnStuckLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_casesOnStuckLHS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_casesOnStuckLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_casesOnStuckLHS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg(lean_object* v_declName_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_env_5_; lean_object* v___x_6_; uint8_t v_tag_7_; 
v___x_4_ = lean_st_ref_get(v___y_2_);
v_env_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_env_5_);
lean_dec(v___x_4_);
v___x_6_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_5_, v_declName_1_);
lean_dec_ref(v_env_5_);
v_tag_7_ = 0;
struct lean_results_1 _res = {v___x_6_, v_tag_7_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg___boxed(lean_object* v_declName_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg(v_declName_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec(v___y_9_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0(lean_object* v_declName_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg(v_declName_12_, v___y_16_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___boxed(lean_object* v_declName_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v_res_26_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0(v_declName_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
lean_dec(v___y_24_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec_ref(v___y_21_);
return v_res_26_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f(lean_object* v_e_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_Expr_getAppFn(v_e_29_);
if (lean_ptr_tag(v___x_38_) == 11)
{
lean_object* v_struct_39_; 
lean_dec_ref(v_e_29_);
v_struct_39_ = lean_ctor_get(v___x_38_, 2);
lean_inc_ref(v_struct_39_);
lean_dec_ref_known(v___x_38_, 3);
v_e_29_ = v_struct_39_;
goto _start;
}
else
{
uint8_t v___x_42_; 
v___x_42_ = l_Lean_Expr_isConst(v___x_38_);
if (v___x_42_ == 0)
{
lean_object* v___x_43_; uint8_t v_tag_44_; 
lean_dec_ref(v___x_38_);
lean_dec_ref(v_e_29_);
v___x_43_ = lean_box(0);
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
else
{
lean_object* v___x_45_; uint8_t v___x_46_; lean_object* v_declName_47_; lean_object* v___y_49_; uint8_t v___x_87_; 
v___x_45_ = l_Lean_instInhabitedExpr;
v___x_46_ = 0;
v_declName_47_ = l_Lean_Expr_constName_x21(v___x_38_);
v___x_87_ = l_Lean_Expr_isApp(v_e_29_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; 
lean_dec_ref(v_e_29_);
v___x_88_ = ((lean_object*)(l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f___closed__0));
v___y_49_ = v___x_88_;
goto v___jp_48_;
}
else
{
lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_89_ = l_Lean_Expr_getAppNumArgs(v_e_29_);
v___x_90_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_89_, v_e_29_);
lean_dec_ref(v_e_29_);
lean_dec(v___x_89_);
v___y_49_ = v___x_90_;
goto v___jp_48_;
}
v___jp_48_:
{
lean_object* v___y_50_; uint8_t v___y_51_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f_spec__0___redArg(v_declName_47_, v_a_33_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
if (v___y_51_ == 0)
{
if (!lean_is_scalar(v___y_50_))
{
lean_object* v_val_77_; lean_object* v_numParams_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
lean_dec_ref(v___x_38_);
v_val_77_ = lean_ctor_get(v___y_50_, 0);
lean_inc(v_val_77_);
lean_dec_ref_known(v___y_50_, 1);
v_numParams_78_ = lean_ctor_get(v_val_77_, 1);
lean_inc(v_numParams_78_);
lean_dec(v_val_77_);
v___x_79_ = lean_array_get_size(v___y_49_);
v___x_80_ = lean_nat_dec_lt(v_numParams_78_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; uint8_t v_tag_82_; 
lean_dec(v_numParams_78_);
lean_dec_ref(v___y_49_);
v___x_81_ = lean_box(0);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_81_, v_tag_82_};
return _res;
}
else
{
lean_object* v___x_83_; 
v___x_83_ = lean_array_get(v___x_45_, v___y_49_, v_numParams_78_);
lean_dec(v_numParams_78_);
lean_dec_ref(v___y_49_);
v_e_29_ = v___x_83_;
goto _start;
}
}
else
{
if (lean_ptr_tag(v___x_38_) == 4)
{
lean_object* v_declName_52_; lean_object* v___x_53_; lean_object* v_env_54_; lean_object* v___x_55_; 
v_declName_52_ = lean_ctor_get(v___x_38_, 0);
lean_inc(v_declName_52_);
lean_dec_ref_known(v___x_38_, 2);
v___x_53_ = lean_st_ref_get(v_a_33_);
v_env_54_ = lean_ctor_get(v___x_53_, 0);
lean_inc_ref(v_env_54_);
lean_dec(v___x_53_);
v___x_55_ = l_Lean_Environment_find_x3f(v_env_54_, v_declName_52_, v___x_46_);
lean_dec(v_declName_52_);
lean_dec_ref(v_env_54_);
if (!lean_is_scalar(v___x_55_))
{
lean_object* v_val_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_76_; 
v_val_56_ = lean_ctor_get(v___x_55_, 0);
v_isSharedCheck_76_ = !lean_is_exclusive(v___x_55_);
if (v_isSharedCheck_76_ == 0)
{
v___x_58_ = v___x_55_;
v_isShared_59_ = v_isSharedCheck_76_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_val_56_);
lean_dec(v___x_55_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_76_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
if (lean_obj_tag(v_val_56_) == 7)
{
lean_object* v_val_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v_val_60_ = lean_ctor_get(v_val_56_, 0);
lean_inc_ref(v_val_60_);
lean_dec_ref_known(v_val_56_, 1);
v___x_61_ = lean_array_get_size(v___y_49_);
v___x_62_ = l_Lean_RecursorVal_getMajorIdx(v_val_60_);
lean_dec_ref(v_val_60_);
v___x_63_ = lean_nat_dec_le(v___x_61_, v___x_62_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_64_ = lean_array_get(v___x_45_, v___y_49_, v___x_62_);
lean_dec(v___x_62_);
lean_dec_ref(v___y_49_);
v___x_65_ = l_Lean_Expr_consumeMData(v___x_64_);
lean_dec(v___x_64_);
v___x_66_ = l_Lean_Expr_isFVar(v___x_65_);
if (v___x_66_ == 0)
{
lean_object* v___x_67_; uint8_t v_tag_68_; 
lean_dec_ref(v___x_65_);
lean_del_object(v___x_58_);
v___x_67_ = lean_box(0);
v_tag_68_ = 0;
struct lean_results_1 _res = {v___x_67_, v_tag_68_};
return _res;
}
else
{
lean_object* v___x_69_; lean_object* v___x_71_; 
v___x_69_ = l_Lean_Expr_fvarId_x21(v___x_65_);
lean_dec_ref(v___x_65_);
if (v_isShared_59_ == 0)
{
lean_ctor_set(v___x_58_, 0, v___x_69_);
v___x_71_ = v___x_58_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v___x_69_);
v___x_71_ = v_reuseFailAlloc_73_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
uint8_t v_tag_72_; 
v_tag_72_ = 0;
struct lean_results_1 _res = {v___x_71_, v_tag_72_};
return _res;
}
}
}
else
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
lean_dec(v___x_62_);
lean_del_object(v___x_58_);
lean_dec_ref(v___y_49_);
v___x_74_ = lean_box(0);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
}
else
{
lean_del_object(v___x_58_);
lean_dec(v_val_56_);
lean_dec_ref(v___y_49_);
goto v___jp_35_;
}
}
}
else
{
lean_dec_ref(v___y_49_);
goto v___jp_35_;
}
}
else
{
lean_dec_ref(v___y_49_);
lean_dec_ref(v___x_38_);
goto v___jp_35_;
}
}
}
else
{
uint8_t v_tag_86_; 
lean_dec_ref(v___y_49_);
lean_dec_ref(v___x_38_);
v_tag_86_ = 1;
struct lean_results_1 _res = {v___y_50_, v_tag_86_};
return _res;
}
}
}
}
v___jp_35_:
{
lean_object* v___x_36_; uint8_t v_tag_37_; 
v___x_36_ = lean_box(0);
v_tag_37_ = 0;
struct lean_results_1 _res = {v___x_36_, v_tag_37_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f___boxed(lean_object* v_e_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f(v_e_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_);
v_res_97_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_97_, 0, _res.v0);
}
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_casesOnStuckLHS_spec__1(size_t v_sz_98_, size_t v_i_99_, lean_object* v_bs_100_){
_start:
{
uint8_t v___x_101_; 
v___x_101_ = lean_usize_dec_lt(v_i_99_, v_sz_98_);
if (v___x_101_ == 0)
{
return v_bs_100_;
}
else
{
lean_object* v_v_102_; lean_object* v_toInductionSubgoal_103_; lean_object* v_mvarId_104_; lean_object* v___x_105_; lean_object* v_bs_x27_106_; size_t v___x_107_; size_t v___x_108_; lean_object* v___x_109_; 
v_v_102_ = lean_array_uget_borrowed(v_bs_100_, v_i_99_);
v_toInductionSubgoal_103_ = lean_ctor_get(v_v_102_, 0);
v_mvarId_104_ = lean_ctor_get(v_toInductionSubgoal_103_, 0);
lean_inc(v_mvarId_104_);
v___x_105_ = lean_unsigned_to_nat(0u);
v_bs_x27_106_ = lean_array_uset(v_bs_100_, v_i_99_, v___x_105_);
v___x_107_ = ((size_t)1ULL);
v___x_108_ = lean_usize_add(v_i_99_, v___x_107_);
v___x_109_ = lean_array_uset(v_bs_x27_106_, v_i_99_, v_mvarId_104_);
v_i_99_ = v___x_108_;
v_bs_100_ = v___x_109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_casesOnStuckLHS_spec__1___boxed(lean_object* v_sz_111_, lean_object* v_i_112_, lean_object* v_bs_113_){
_start:
{
size_t v_sz_boxed_114_; size_t v_i_boxed_115_; lean_object* v_res_116_; 
v_sz_boxed_114_ = lean_unbox_usize(v_sz_111_);
lean_dec(v_sz_111_);
v_i_boxed_115_ = lean_unbox_usize(v_i_112_);
lean_dec(v_i_112_);
v_res_116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_casesOnStuckLHS_spec__1(v_sz_boxed_114_, v_i_boxed_115_, v_bs_113_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0_spec__0(lean_object* v_msgData_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v___x_123_; lean_object* v_env_124_; uint8_t v___x_125_; lean_object* v_env_126_; lean_object* v___x_127_; lean_object* v_toCold_128_; lean_object* v_mctx_129_; lean_object* v_lctx_130_; lean_object* v_options_131_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v_tag_134_; 
v___x_123_ = lean_st_ref_get(v___y_121_);
v_env_124_ = lean_ctor_get(v___x_123_, 0);
lean_inc_ref(v_env_124_);
lean_dec(v___x_123_);
v___x_125_ = 0;
v_env_126_ = l_Lean_Environment_setRecordingDeps(v_env_124_, v___x_125_);
v___x_127_ = lean_st_ref_get(v___y_119_);
v_toCold_128_ = lean_ctor_get(v___y_120_, 0);
v_mctx_129_ = lean_ctor_get(v___x_127_, 0);
lean_inc_ref(v_mctx_129_);
lean_dec(v___x_127_);
v_lctx_130_ = lean_ctor_get(v___y_118_, 2);
v_options_131_ = lean_ctor_get(v_toCold_128_, 2);
lean_inc_ref(v_options_131_);
lean_inc_ref(v_lctx_130_);
v___x_132_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_132_, 0, v_env_126_);
lean_ctor_set(v___x_132_, 1, v_mctx_129_);
lean_ctor_set(v___x_132_, 2, v_lctx_130_);
lean_ctor_set(v___x_132_, 3, v_options_131_);
v___x_133_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
lean_ctor_set(v___x_133_, 1, v_msgData_117_);
v_tag_134_ = 0;
struct lean_results_1 _res = {v___x_133_, v_tag_134_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0_spec__0___boxed(lean_object* v_msgData_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0_spec__0(v_msgData_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg(lean_object* v_msg_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v_ref_148_; lean_object* v___y_149_; uint8_t v___y_150_; lean_object* v___x_151_; uint8_t v_tag_152_; 
v_ref_148_ = lean_ctor_get(v___y_145_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0_spec__0(v_msg_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
lean_inc(v_ref_148_);
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v_ref_148_);
lean_ctor_set(v___x_151_, 1, v___y_149_);
v_tag_152_ = 1;
struct lean_results_1 _res = {v___x_151_, v_tag_152_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg___boxed(lean_object* v_msg_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg(v_msg_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
return v_res_159_;
}
}
static lean_object* _init_l_Lean_Meta_casesOnStuckLHS___closed__1(void){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_161_ = ((lean_object*)(l_Lean_Meta_casesOnStuckLHS___closed__0));
v___x_162_ = l_Lean_stringToMessageData(v___x_161_);
return v___x_162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_casesOnStuckLHS(lean_object* v_mvarId_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v___y_172_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___y_179_; uint8_t v___y_180_; 
lean_inc(v_mvarId_165_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_);
v___y_179_ = _res.v0;
v___y_180_ = _res.v1;
}
if (v___y_180_ == 0)
{
lean_object* v___y_181_; uint8_t v___y_182_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v___y_179_, v_a_166_, v_a_167_, v_a_168_, v_a_169_);
v___y_181_ = _res.v0;
v___y_182_ = _res.v1;
}
if (v___y_182_ == 0)
{
if (lean_obj_tag(v___y_181_) == 1)
{
lean_object* v_val_183_; lean_object* v_snd_184_; lean_object* v___y_185_; uint8_t v___y_186_; 
v_val_183_ = lean_ctor_get(v___y_181_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v___y_181_, 1);
v_snd_184_ = lean_ctor_get(v_val_183_, 1);
lean_inc(v_snd_184_);
lean_dec(v_val_183_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_CasesOnStuckLHS_0__Lean_Meta_casesOnStuckLHS_findFVar_x3f(v_snd_184_, v_a_166_, v_a_167_, v_a_168_, v_a_169_);
v___y_185_ = _res.v0;
v___y_186_ = _res.v1;
}
if (v___y_186_ == 0)
{
if (lean_obj_tag(v___y_185_) == 1)
{
lean_object* v_val_187_; lean_object* v___x_188_; uint8_t v___x_189_; lean_object* v___x_190_; lean_object* v___y_191_; uint8_t v___y_192_; 
v_val_187_ = lean_ctor_get(v___y_185_, 0);
lean_inc(v_val_187_);
lean_dec_ref_known(v___y_185_, 1);
v___x_188_ = ((lean_object*)(l_Lean_Meta_casesOnStuckLHS___closed__2));
v___x_189_ = 0;
v___x_190_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_165_, v_val_187_, v___x_188_, v___x_189_, v___x_190_, v___x_189_, v_a_166_, v_a_167_, v_a_168_, v_a_169_);
v___y_191_ = _res.v0;
v___y_192_ = _res.v1;
}
if (v___y_192_ == 0)
{
size_t v_sz_193_; size_t v___x_194_; lean_object* v___x_195_; uint8_t v_tag_196_; 
v_sz_193_ = lean_array_size(v___y_191_);
v___x_194_ = ((size_t)0ULL);
v___x_195_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_casesOnStuckLHS_spec__1(v_sz_193_, v___x_194_, v___y_191_);
v_tag_196_ = 0;
struct lean_results_1 _res = {v___x_195_, v_tag_196_};
return _res;
}
else
{
uint8_t v_tag_197_; 
v_tag_197_ = 1;
struct lean_results_1 _res = {v___y_191_, v_tag_197_};
return _res;
}
}
else
{
lean_dec(v___y_185_);
lean_dec(v_mvarId_165_);
v___y_172_ = v_a_166_;
v___y_173_ = v_a_167_;
v___y_174_ = v_a_168_;
v___y_175_ = v_a_169_;
goto v___jp_171_;
}
}
else
{
uint8_t v_tag_198_; 
lean_dec(v_mvarId_165_);
v_tag_198_ = 1;
struct lean_results_1 _res = {v___y_185_, v_tag_198_};
return _res;
}
}
else
{
lean_dec(v___y_181_);
lean_dec(v_mvarId_165_);
v___y_172_ = v_a_166_;
v___y_173_ = v_a_167_;
v___y_174_ = v_a_168_;
v___y_175_ = v_a_169_;
goto v___jp_171_;
}
}
else
{
uint8_t v_tag_199_; 
lean_dec(v_mvarId_165_);
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_181_, v_tag_199_};
return _res;
}
}
else
{
uint8_t v_tag_200_; 
lean_dec(v_mvarId_165_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_179_, v_tag_200_};
return _res;
}
v___jp_171_:
{
lean_object* v___x_176_; 
v___x_176_ = lean_obj_once(&l_Lean_Meta_casesOnStuckLHS___closed__1, &l_Lean_Meta_casesOnStuckLHS___closed__1_once, _init_l_Lean_Meta_casesOnStuckLHS___closed__1);
return l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg(v___x_176_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_casesOnStuckLHS___boxed(lean_object* v_mvarId_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_){
_start:
{
lean_object* v_res_207_; 
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS(v_mvarId_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
v_res_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_207_, 0, _res.v0);
}
lean_dec(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
return v_res_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0(lean_object* v_00_u03b1_208_, lean_object* v_msg_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___redArg(v_msg_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0___boxed(lean_object* v_00_u03b1_217_, lean_object* v_msg_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v_res_224_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_casesOnStuckLHS_spec__0(v_00_u03b1_217_, v_msg_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
v_res_224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_224_, 0, _res.v0);
}
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
return v_res_224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_casesOnStuckLHS_x3f(lean_object* v_mvarId_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_){
_start:
{
lean_object* v___y_231_; uint8_t v___y_232_; 
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS(v_mvarId_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_);
v___y_231_ = _res.v0;
v___y_232_ = _res.v1;
}
if (v___y_232_ == 0)
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
v___x_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_233_, 0, v___y_231_);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
else
{
uint8_t v___x_235_; 
v___x_235_ = l_Lean_Exception_isInterrupt(v___y_231_);
if (v___x_235_ == 0)
{
uint8_t v___x_236_; 
lean_inc(v___y_231_);
v___x_236_ = l_Lean_Exception_isRuntime(v___y_231_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; uint8_t v_tag_238_; 
lean_dec(v___y_231_);
v___x_237_ = lean_box(0);
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
else
{
uint8_t v_tag_239_; 
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_231_, v_tag_239_};
return _res;
}
}
else
{
uint8_t v_tag_240_; 
v_tag_240_ = 1;
struct lean_results_1 _res = {v___y_231_, v_tag_240_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_casesOnStuckLHS_x3f___boxed(lean_object* v_mvarId_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_Meta_casesOnStuckLHS_x3f(v_mvarId_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
lean_dec_ref(v_a_242_);
return v_res_247_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_ProjFns(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_ProjFns(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_CasesOnStuckLHS(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_CasesOnStuckLHS(builtin);
}
#ifdef __cplusplus
}
#endif
