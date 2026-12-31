// Lean compiler output
// Module: Lean.Meta.CheckTactic
// Imports: public import Lean.Meta.Basic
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
static const lean_string_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__0 = (const lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__0_value;
static const lean_string_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__1 = (const lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__1_value;
static const lean_string_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "CheckTactic"};
static const lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__2 = (const lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__2_value;
static const lean_string_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "CheckGoalType"};
static const lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__3 = (const lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__3_value;
static const lean_ctor_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(247, 143, 161, 121, 96, 248, 163, 181)}};
static const lean_ctor_object l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__3_value),LEAN_SCALAR_PTR_LITERAL(163, 32, 18, 100, 143, 172, 116, 158)}};
static const lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4 = (const lean_object*)&l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_CheckTactic_mkCheckGoalType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Goal"};
static const lean_object* l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__0 = (const lean_object*)&l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__0_value;
static lean_once_cell_t l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__1;
static const lean_string_object l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "\nis expected to match "};
static const lean_object* l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__2 = (const lean_object*)&l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__2_value;
static lean_once_cell_t l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_CheckTactic_matchCheckGoalType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CheckTactic_matchCheckGoalType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_CheckTactic_mkCheckGoalType(lean_object* v_val_10_, lean_object* v_type_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___y_17_; uint8_t v___y_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_12_, v_a_13_, v_a_14_, v_a_15_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v_tag_24_; 
v___x_19_ = ((lean_object*)(l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4));
v___x_20_ = lean_box(0);
v___x_21_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_21_, 0, v___y_17_);
lean_ctor_set(v___x_21_, 1, v___x_20_);
v___x_22_ = l_Lean_mkConst(v___x_19_, v___x_21_);
v___x_23_ = l_Lean_mkAppB(v___x_22_, v_type_11_, v_val_10_);
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
else
{
uint8_t v_tag_25_; 
lean_dec_ref(v_type_11_);
lean_dec_ref(v_val_10_);
v_tag_25_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_25_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CheckTactic_mkCheckGoalType___boxed(lean_object* v_val_26_, lean_object* v_type_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Meta_CheckTactic_mkCheckGoalType(v_val_26_, v_type_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0_spec__1(lean_object* v_msgData_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
uint32_t v_idx_40_; lean_object* v_env_41_; uint8_t v___x_42_; lean_object* v_env_43_; lean_object* v___x_44_; lean_object* v_toCold_45_; lean_object* v_mctx_46_; lean_object* v_lctx_47_; lean_object* v_options_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v_tag_51_; 
v_idx_40_ = 0;
v_env_41_ = lean_st_ref_get_field(v___y_38_, v_idx_40_);
v___x_42_ = 0;
v_env_43_ = l_Lean_Environment_setRecordingDeps(v_env_41_, v___x_42_);
v___x_44_ = lean_st_ref_get(v___y_36_);
v_toCold_45_ = lean_ctor_get(v___y_37_, 0);
v_mctx_46_ = lean_ctor_get(v___x_44_, 0);
lean_inc_ref(v_mctx_46_);
lean_dec(v___x_44_);
v_lctx_47_ = lean_ctor_get(v___y_35_, 2);
v_options_48_ = lean_ctor_get(v_toCold_45_, 2);
lean_inc_ref(v_options_48_);
lean_inc_ref(v_lctx_47_);
v___x_49_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_49_, 0, v_env_43_);
lean_ctor_set(v___x_49_, 1, v_mctx_46_);
lean_ctor_set(v___x_49_, 2, v_lctx_47_);
lean_ctor_set(v___x_49_, 3, v_options_48_);
v___x_50_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
lean_ctor_set(v___x_50_, 1, v_msgData_34_);
v_tag_51_ = 0;
struct lean_results_1 _res = {v___x_50_, v_tag_51_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0_spec__1(v_msgData_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg(lean_object* v_msg_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_ref_65_; lean_object* v___y_66_; uint8_t v___y_67_; lean_object* v___x_68_; uint8_t v_tag_69_; 
v_ref_65_ = lean_ctor_get(v___y_62_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0_spec__1(v_msg_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
v___y_66_ = _res.v0;
v___y_67_ = _res.v1;
}
lean_inc(v_ref_65_);
v___x_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_68_, 0, v_ref_65_);
lean_ctor_set(v___x_68_, 1, v___y_66_);
v_tag_69_ = 1;
struct lean_results_1 _res = {v___x_68_, v_tag_69_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg___boxed(lean_object* v_msg_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
lean_object* v_res_76_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg(v_msg_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
v_res_76_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_76_, 0, _res.v0);
}
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
return v_res_76_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg(lean_object* v_ref_77_, lean_object* v_msg_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v_toCold_84_; lean_object* v_currRecDepth_85_; lean_object* v_ref_86_; uint16_t v_optionFlags_87_; uint8_t v_suppressElabErrors_88_; uint8_t v_checkDeprecated_89_; uint8_t v_isRecordingDeps_90_; lean_object* v_ref_91_; lean_object* v___x_92_; lean_object* v___y_93_; uint8_t v___y_94_; 
v_toCold_84_ = lean_ctor_get(v___y_81_, 0);
v_currRecDepth_85_ = lean_ctor_get(v___y_81_, 1);
v_ref_86_ = lean_ctor_get(v___y_81_, 2);
v_optionFlags_87_ = lean_ctor_get_uint16(v___y_81_, sizeof(void*)*3);
v_suppressElabErrors_88_ = lean_ctor_get_uint8(v___y_81_, sizeof(void*)*3 + 2);
v_checkDeprecated_89_ = lean_ctor_get_uint8(v___y_81_, sizeof(void*)*3 + 3);
v_isRecordingDeps_90_ = lean_ctor_get_uint8(v___y_81_, sizeof(void*)*3 + 4);
v_ref_91_ = l_Lean_replaceRef(v_ref_77_, v_ref_86_);
lean_inc(v_currRecDepth_85_);
lean_inc_ref(v_toCold_84_);
v___x_92_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_92_, 0, v_toCold_84_);
lean_ctor_set(v___x_92_, 1, v_currRecDepth_85_);
lean_ctor_set(v___x_92_, 2, v_ref_91_);
lean_ctor_set_uint16(v___x_92_, sizeof(void*)*3, v_optionFlags_87_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*3 + 2, v_suppressElabErrors_88_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*3 + 3, v_checkDeprecated_89_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*3 + 4, v_isRecordingDeps_90_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg(v_msg_78_, v___y_79_, v___y_80_, v___x_92_, v___y_82_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
lean_dec_ref_known(v___x_92_, 3);
struct lean_results_1 _res = {v___y_93_, v___y_94_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg___boxed(lean_object* v_ref_95_, lean_object* v_msg_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg(v_ref_95_, v_msg_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v_ref_95_);
return v_res_102_;
}
}
static lean_object* _init_l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__1(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_104_ = ((lean_object*)(l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__0));
v___x_105_ = l_Lean_stringToMessageData(v___x_104_);
return v___x_105_;
}
}
static lean_object* _init_l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__3(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = ((lean_object*)(l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__2));
v___x_108_ = l_Lean_stringToMessageData(v___x_107_);
return v___x_108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_CheckTactic_matchCheckGoalType(lean_object* v_stx_109_, lean_object* v_goalType_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
lean_object* v___y_116_; uint8_t v___y_117_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v___y_116_ = _res.v0;
v___y_117_ = _res.v1;
}
if (v___y_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; lean_object* v___x_121_; lean_object* v___y_122_; uint8_t v___y_123_; 
lean_inc(v___y_116_);
v___x_118_ = l_Lean_Expr_sort___override(v___y_116_);
v___x_119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
v___x_120_ = 0;
v___x_121_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_119_, v___x_120_, v___x_121_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v___y_122_ = _res.v0;
v___y_123_ = _res.v1;
}
if (v___y_123_ == 0)
{
lean_object* v___x_124_; lean_object* v___y_125_; uint8_t v___y_126_; 
lean_inc(v___y_122_);
v___x_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_124_, 0, v___y_122_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_124_, v___x_120_, v___x_121_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___y_140_; uint8_t v___y_141_; 
v___x_131_ = ((lean_object*)(l_Lean_Meta_CheckTactic_mkCheckGoalType___closed__4));
v___x_132_ = lean_box(0);
lean_inc(v___y_116_);
v___x_133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_133_, 0, v___y_116_);
lean_ctor_set(v___x_133_, 1, v___x_132_);
v___x_134_ = l_Lean_Expr_const___override(v___x_131_, v___x_133_);
v___x_135_ = lean_unsigned_to_nat(2u);
v___x_136_ = lean_mk_empty_array_with_capacity(v___x_135_);
lean_inc(v___y_122_);
v___x_137_ = lean_array_push(v___x_136_, v___y_122_);
lean_inc(v___y_125_);
v___x_138_ = lean_array_push(v___x_137_, v___y_125_);
v___x_139_ = l_Lean_mkAppN(v___x_134_, v___x_138_);
lean_dec_ref(v___x_138_);
lean_inc_ref(v___x_139_);
lean_inc_ref(v_goalType_110_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_goalType_110_, v___x_139_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
uint8_t v___x_142_; 
v___x_142_ = lean_unbox(v___y_140_);
lean_dec(v___y_140_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___y_150_; uint8_t v___y_151_; uint8_t v_tag_152_; 
lean_dec(v___y_125_);
lean_dec(v___y_122_);
lean_dec(v___y_116_);
v___x_143_ = lean_obj_once(&l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__1, &l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__1_once, _init_l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__1);
v___x_144_ = l_Lean_indentExpr(v_goalType_110_);
v___x_145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_145_, 0, v___x_143_);
lean_ctor_set(v___x_145_, 1, v___x_144_);
v___x_146_ = lean_obj_once(&l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__3, &l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__3_once, _init_l_Lean_Meta_CheckTactic_matchCheckGoalType___closed__3);
v___x_147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_145_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = l_Lean_indentExpr(v___x_139_);
v___x_149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_149_, 0, v___x_147_);
lean_ctor_set(v___x_149_, 1, v___x_148_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg(v_stx_109_, v___x_149_, v_a_111_, v_a_112_, v_a_113_, v_a_114_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
v_tag_152_ = 1;
struct lean_results_1 _res = {v___y_150_, v_tag_152_};
return _res;
}
else
{
lean_dec_ref(v___x_139_);
lean_dec_ref(v_goalType_110_);
goto v___jp_127_;
}
}
else
{
uint8_t v_tag_153_; 
lean_dec_ref(v___x_139_);
lean_dec(v___y_125_);
lean_dec(v___y_122_);
lean_dec(v___y_116_);
lean_dec_ref(v_goalType_110_);
v_tag_153_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_153_};
return _res;
}
v___jp_127_:
{
lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_128_, 0, v___y_122_);
lean_ctor_set(v___x_128_, 1, v___y_116_);
v___x_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_129_, 0, v___y_125_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
else
{
uint8_t v_tag_154_; 
lean_dec(v___y_122_);
lean_dec(v___y_116_);
lean_dec_ref(v_goalType_110_);
v_tag_154_ = 1;
struct lean_results_1 _res = {v___y_125_, v_tag_154_};
return _res;
}
}
else
{
uint8_t v_tag_155_; 
lean_dec(v___y_116_);
lean_dec_ref(v_goalType_110_);
v_tag_155_ = 1;
struct lean_results_1 _res = {v___y_122_, v_tag_155_};
return _res;
}
}
else
{
uint8_t v_tag_156_; 
lean_dec_ref(v_goalType_110_);
v_tag_156_ = 1;
struct lean_results_1 _res = {v___y_116_, v_tag_156_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CheckTactic_matchCheckGoalType___boxed(lean_object* v_stx_157_, lean_object* v_goalType_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
lean_object* v_res_164_; 
{
struct lean_results_1 _res = l_Lean_Meta_CheckTactic_matchCheckGoalType(v_stx_157_, v_goalType_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v_res_164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_164_, 0, _res.v0);
}
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
lean_dec(v_a_160_);
lean_dec_ref(v_a_159_);
lean_dec(v_stx_157_);
return v_res_164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0(lean_object* v_00_u03b1_165_, lean_object* v_ref_166_, lean_object* v_msg_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___redArg(v_ref_166_, v_msg_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0___boxed(lean_object* v_00_u03b1_175_, lean_object* v_ref_176_, lean_object* v_msg_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0(v_00_u03b1_175_, v_ref_176_, v_msg_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v_ref_176_);
return v_res_183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0(lean_object* v_00_u03b1_184_, lean_object* v_msg_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___redArg(v_msg_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0___boxed(lean_object* v_00_u03b1_193_, lean_object* v_msg_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Meta_CheckTactic_matchCheckGoalType_spec__0_spec__0(v_00_u03b1_193_, v_msg_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
return v_res_200_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_CheckTactic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_CheckTactic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_CheckTactic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CheckTactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_CheckTactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_CheckTactic(builtin);
}
#ifdef __cplusplus
}
#endif
