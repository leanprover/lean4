// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Proj
// Imports: public import Lean.Meta.Tactic.Grind.Types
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_isCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_Grind_propagateProjEq_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateProjEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateProjEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateProjEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateProjEq___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateProjEq___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateProjEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(76, 196, 184, 102, 66, 127, 118, 164)}};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_propagateProjEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateProjEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateProjEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__6;
static const lean_array_object l_Lean_Meta_Grind_propagateProjEq___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_propagateProjEq___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_propagateProjEq___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateProjEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateProjEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_Grind_propagateProjEq_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg(lean_object* v_declName_1_, lean_object* v___y_2_){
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
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg___boxed(lean_object* v_declName_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg(v_declName_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec(v___y_9_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0(lean_object* v_declName_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg(v_declName_12_, v___y_22_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___boxed(lean_object* v_declName_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0(v_declName_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec(v___y_27_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_Grind_propagateProjEq_spec__2___redArg(lean_object* v_a_39_, lean_object* v_b_40_){
_start:
{
lean_object* v_array_41_; lean_object* v_start_42_; lean_object* v_stop_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_56_; 
v_array_41_ = lean_ctor_get(v_a_39_, 0);
v_start_42_ = lean_ctor_get(v_a_39_, 1);
v_stop_43_ = lean_ctor_get(v_a_39_, 2);
v_isSharedCheck_56_ = !lean_is_exclusive(v_a_39_);
if (v_isSharedCheck_56_ == 0)
{
v___x_45_ = v_a_39_;
v_isShared_46_ = v_isSharedCheck_56_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_stop_43_);
lean_inc(v_start_42_);
lean_inc(v_array_41_);
lean_dec(v_a_39_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_56_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
uint8_t v___x_47_; 
v___x_47_ = lean_nat_dec_lt(v_start_42_, v_stop_43_);
if (v___x_47_ == 0)
{
lean_del_object(v___x_45_);
lean_dec(v_stop_43_);
lean_dec(v_start_42_);
lean_dec_ref(v_array_41_);
return v_b_40_;
}
else
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_51_; 
v___x_48_ = lean_unsigned_to_nat(1u);
v___x_49_ = lean_nat_add(v_start_42_, v___x_48_);
lean_inc_ref(v_array_41_);
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 1, v___x_49_);
v___x_51_ = v___x_45_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v_array_41_);
lean_ctor_set(v_reuseFailAlloc_55_, 1, v___x_49_);
lean_ctor_set(v_reuseFailAlloc_55_, 2, v_stop_43_);
v___x_51_ = v_reuseFailAlloc_55_;
goto v_reusejp_50_;
}
v_reusejp_50_:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_array_fget(v_array_41_, v_start_42_);
lean_dec(v_start_42_);
lean_dec_ref(v_array_41_);
v___x_53_ = lean_array_push(v_b_40_, v___x_52_);
v_a_39_ = v___x_51_;
v_b_40_ = v___x_53_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1_spec__1(lean_object* v_msgData_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v___x_63_; lean_object* v_env_64_; uint8_t v___x_65_; lean_object* v_env_66_; lean_object* v___x_67_; lean_object* v_toCold_68_; lean_object* v_mctx_69_; lean_object* v_lctx_70_; lean_object* v_options_71_; lean_object* v___x_72_; lean_object* v___x_73_; uint8_t v_tag_74_; 
v___x_63_ = lean_st_ref_get(v___y_61_);
v_env_64_ = lean_ctor_get(v___x_63_, 0);
lean_inc_ref(v_env_64_);
lean_dec(v___x_63_);
v___x_65_ = 0;
v_env_66_ = l_Lean_Environment_setRecordingDeps(v_env_64_, v___x_65_);
v___x_67_ = lean_st_ref_get(v___y_59_);
v_toCold_68_ = lean_ctor_get(v___y_60_, 0);
v_mctx_69_ = lean_ctor_get(v___x_67_, 0);
lean_inc_ref(v_mctx_69_);
lean_dec(v___x_67_);
v_lctx_70_ = lean_ctor_get(v___y_58_, 2);
v_options_71_ = lean_ctor_get(v_toCold_68_, 2);
lean_inc_ref(v_options_71_);
lean_inc_ref(v_lctx_70_);
v___x_72_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_72_, 0, v_env_66_);
lean_ctor_set(v___x_72_, 1, v_mctx_69_);
lean_ctor_set(v___x_72_, 2, v_lctx_70_);
lean_ctor_set(v___x_72_, 3, v_options_71_);
v___x_73_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
lean_ctor_set(v___x_73_, 1, v_msgData_57_);
v_tag_74_ = 0;
struct lean_results_1 _res = {v___x_73_, v_tag_74_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1_spec__1___boxed(lean_object* v_msgData_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1_spec__1(v_msgData_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg(lean_object* v_cls_85_, lean_object* v_msg_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v_ref_92_; lean_object* v___y_93_; uint8_t v___y_94_; lean_object* v___x_95_; lean_object* v_traceState_96_; lean_object* v_env_97_; lean_object* v_nextMacroScope_98_; lean_object* v_ngen_99_; lean_object* v_auxDeclNGen_100_; lean_object* v_cache_101_; lean_object* v_recordedDeps_102_; lean_object* v_messages_103_; lean_object* v_infoState_104_; lean_object* v_snapshotTasks_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_133_; 
v_ref_92_ = lean_ctor_get(v___y_89_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1_spec__1(v_msg_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
v___x_95_ = lean_st_ref_take(v___y_90_);
v_traceState_96_ = lean_ctor_get(v___x_95_, 4);
v_env_97_ = lean_ctor_get(v___x_95_, 0);
v_nextMacroScope_98_ = lean_ctor_get(v___x_95_, 1);
v_ngen_99_ = lean_ctor_get(v___x_95_, 2);
v_auxDeclNGen_100_ = lean_ctor_get(v___x_95_, 3);
v_cache_101_ = lean_ctor_get(v___x_95_, 5);
v_recordedDeps_102_ = lean_ctor_get(v___x_95_, 6);
v_messages_103_ = lean_ctor_get(v___x_95_, 7);
v_infoState_104_ = lean_ctor_get(v___x_95_, 8);
v_snapshotTasks_105_ = lean_ctor_get(v___x_95_, 9);
v_isSharedCheck_133_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_133_ == 0)
{
v___x_107_ = v___x_95_;
v_isShared_108_ = v_isSharedCheck_133_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_snapshotTasks_105_);
lean_inc(v_infoState_104_);
lean_inc(v_messages_103_);
lean_inc(v_recordedDeps_102_);
lean_inc(v_cache_101_);
lean_inc(v_traceState_96_);
lean_inc(v_auxDeclNGen_100_);
lean_inc(v_ngen_99_);
lean_inc(v_nextMacroScope_98_);
lean_inc(v_env_97_);
lean_dec(v___x_95_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_133_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
uint64_t v_tid_109_; lean_object* v_traces_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_132_; 
v_tid_109_ = lean_ctor_get_uint64(v_traceState_96_, sizeof(void*)*1);
v_traces_110_ = lean_ctor_get(v_traceState_96_, 0);
v_isSharedCheck_132_ = !lean_is_exclusive(v_traceState_96_);
if (v_isSharedCheck_132_ == 0)
{
v___x_112_ = v_traceState_96_;
v_isShared_113_ = v_isSharedCheck_132_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_traces_110_);
lean_dec(v_traceState_96_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_132_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_114_; lean_object* v___x_115_; double v___x_116_; uint8_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_125_; 
v___x_114_ = lean_box(0);
v___x_115_ = lean_box(0);
v___x_116_ = lean_float_of_bits(0ULL);
v___x_117_ = 0;
v___x_118_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__0));
v___x_119_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_119_, 0, v_cls_85_);
lean_ctor_set(v___x_119_, 1, v___x_115_);
lean_ctor_set(v___x_119_, 2, v___x_118_);
lean_ctor_set_float(v___x_119_, sizeof(void*)*3, v___x_116_);
lean_ctor_set_float(v___x_119_, sizeof(void*)*3 + 8, v___x_116_);
lean_ctor_set_uint8(v___x_119_, sizeof(void*)*3 + 16, v___x_117_);
v___x_120_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___closed__1));
v___x_121_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_121_, 0, v___x_119_);
lean_ctor_set(v___x_121_, 1, v___y_93_);
lean_ctor_set(v___x_121_, 2, v___x_120_);
lean_inc(v_ref_92_);
v___x_122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_122_, 0, v_ref_92_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = l_Lean_PersistentArray_push___redArg(v_traces_110_, v___x_122_);
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 0, v___x_123_);
v___x_125_ = v___x_112_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_123_);
lean_ctor_set_uint64(v_reuseFailAlloc_131_, sizeof(void*)*1, v_tid_109_);
v___x_125_ = v_reuseFailAlloc_131_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_127_; 
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 4, v___x_125_);
v___x_127_ = v___x_107_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_env_97_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_nextMacroScope_98_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v_ngen_99_);
lean_ctor_set(v_reuseFailAlloc_130_, 3, v_auxDeclNGen_100_);
lean_ctor_set(v_reuseFailAlloc_130_, 4, v___x_125_);
lean_ctor_set(v_reuseFailAlloc_130_, 5, v_cache_101_);
lean_ctor_set(v_reuseFailAlloc_130_, 6, v_recordedDeps_102_);
lean_ctor_set(v_reuseFailAlloc_130_, 7, v_messages_103_);
lean_ctor_set(v_reuseFailAlloc_130_, 8, v_infoState_104_);
lean_ctor_set(v_reuseFailAlloc_130_, 9, v_snapshotTasks_105_);
v___x_127_ = v_reuseFailAlloc_130_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_128_; uint8_t v_tag_129_; 
v___x_128_ = lean_st_ref_put(v___y_90_, v___x_127_);
v_tag_129_ = 0;
struct lean_results_1 _res = {v___x_114_, v_tag_129_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg___boxed(lean_object* v_cls_134_, lean_object* v_msg_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg(v_cls_134_, v_msg_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_);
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
static lean_object* _init_l_Lean_Meta_Grind_propagateProjEq___closed__6(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_152_ = ((lean_object*)(l_Lean_Meta_Grind_propagateProjEq___closed__3));
v___x_153_ = ((lean_object*)(l_Lean_Meta_Grind_propagateProjEq___closed__5));
v___x_154_ = l_Lean_Name_append(v___x_153_, v___x_152_);
return v___x_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateProjEq(lean_object* v_parent_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_Expr_getAppFn(v_parent_157_);
if (lean_ptr_tag(v___x_169_) == 4)
{
lean_object* v_declName_170_; lean_object* v___y_171_; uint8_t v___y_172_; 
v_declName_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_declName_170_);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Grind_propagateProjEq_spec__0___redArg(v_declName_170_, v_a_167_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
if (lean_obj_tag(v___y_171_) == 1)
{
lean_object* v_val_173_; lean_object* v_ctorName_174_; lean_object* v_numParams_175_; lean_object* v_i_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v_val_173_ = lean_ctor_get(v___y_171_, 0);
lean_inc(v_val_173_);
lean_dec_ref_known(v___y_171_, 1);
v_ctorName_174_ = lean_ctor_get(v_val_173_, 0);
lean_inc(v_ctorName_174_);
v_numParams_175_ = lean_ctor_get(v_val_173_, 1);
lean_inc(v_numParams_175_);
v_i_176_ = lean_ctor_get(v_val_173_, 2);
lean_inc(v_i_176_);
lean_dec(v_val_173_);
v___x_177_ = lean_unsigned_to_nat(1u);
v___x_178_ = lean_nat_add(v_numParams_175_, v___x_177_);
v___x_179_ = l_Lean_Expr_getAppNumArgs(v_parent_157_);
v___x_180_ = lean_nat_dec_eq(v___x_178_, v___x_179_);
lean_dec(v___x_179_);
lean_dec(v___x_178_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; uint8_t v_tag_182_; 
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec(v_ctorName_174_);
lean_dec_ref_known(v___x_169_, 2);
lean_dec_ref(v_parent_157_);
v___x_181_ = lean_box(0);
v_tag_182_ = 0;
struct lean_results_1 _res = {v___x_181_, v_tag_182_};
return _res;
}
else
{
lean_object* v___y_183_; uint8_t v___y_184_; 
lean_inc_ref(v_parent_157_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_parent_157_, v_a_158_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
uint8_t v___x_185_; 
v___x_185_ = lean_unbox(v___y_183_);
lean_dec(v___y_183_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; uint8_t v_tag_187_; 
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec(v_ctorName_174_);
lean_dec_ref_known(v___x_169_, 2);
lean_dec_ref(v_parent_157_);
v___x_186_ = lean_box(0);
v_tag_187_ = 0;
struct lean_results_1 _res = {v___x_186_, v_tag_187_};
return _res;
}
else
{
lean_object* v___x_188_; lean_object* v___y_189_; uint8_t v___y_190_; 
v___x_188_ = l_Lean_Expr_appArg_x21(v_parent_157_);
lean_inc_ref(v___x_188_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v___x_188_, v_a_158_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
v___y_189_ = _res.v0;
v___y_190_ = _res.v1;
}
if (v___y_190_ == 0)
{
lean_object* v_self_191_; uint8_t v_heqProofs_192_; lean_object* v___y_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v_parentNew_220_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_225_; lean_object* v___y_226_; lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v___y_229_; lean_object* v___y_230_; lean_object* v_parentNew_244_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v___y_253_; lean_object* v___y_254_; lean_object* v___y_261_; uint8_t v___x_271_; 
v_self_191_ = lean_ctor_get(v___y_189_, 0);
lean_inc_ref(v_self_191_);
v_heqProofs_192_ = lean_ctor_get_uint8(v___y_189_, sizeof(void*)*12 + 4);
lean_dec(v___y_189_);
v___x_271_ = l_Lean_Expr_isAppOf(v_self_191_, v_ctorName_174_);
lean_dec(v_ctorName_174_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; uint8_t v_tag_273_; 
lean_dec_ref(v_self_191_);
lean_dec_ref(v___x_188_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec_ref_known(v___x_169_, 2);
lean_dec_ref(v_parent_157_);
v___x_272_ = lean_box(0);
v_tag_273_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_273_};
return _res;
}
else
{
size_t v___x_274_; size_t v___x_275_; uint8_t v___x_276_; 
v___x_274_ = lean_ptr_addr(v___x_188_);
lean_dec_ref(v___x_188_);
v___x_275_ = lean_ptr_addr(v_self_191_);
v___x_276_ = lean_usize_dec_eq(v___x_274_, v___x_275_);
if (v___x_276_ == 0)
{
if (v_heqProofs_192_ == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___y_279_; uint8_t v___y_280_; 
lean_dec_ref_known(v___x_169_, 2);
v___x_277_ = l_Lean_Expr_appFn_x21(v_parent_157_);
lean_inc_ref(v_self_191_);
v___x_278_ = l_Lean_Expr_app___override(v___x_277_, v_self_191_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_278_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
v_parentNew_244_ = v___y_279_;
v___y_245_ = v_a_158_;
v___y_246_ = v_a_159_;
v___y_247_ = v_a_160_;
v___y_248_ = v_a_161_;
v___y_249_ = v_a_162_;
v___y_250_ = v_a_163_;
v___y_251_ = v_a_164_;
v___y_252_ = v_a_165_;
v___y_253_ = v_a_166_;
v___y_254_ = v_a_167_;
goto v___jp_243_;
}
else
{
uint8_t v_tag_281_; 
lean_dec_ref(v_self_191_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec_ref(v_parent_157_);
v_tag_281_ = 1;
struct lean_results_1 _res = {v___y_279_, v_tag_281_};
return _res;
}
}
else
{
uint8_t v___x_282_; 
v___x_282_ = l_Lean_Expr_isApp(v_self_191_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; 
v___x_283_ = ((lean_object*)(l_Lean_Meta_Grind_propagateProjEq___closed__7));
v___y_261_ = v___x_283_;
goto v___jp_260_;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = l_Lean_Expr_getAppNumArgs(v_self_191_);
v___x_285_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_284_, v_self_191_);
lean_dec(v___x_284_);
v___y_261_ = v___x_285_;
goto v___jp_260_;
}
}
}
else
{
lean_dec_ref_known(v___x_169_, 2);
v_parentNew_220_ = v_parent_157_;
v___y_221_ = v_a_158_;
v___y_222_ = v_a_159_;
v___y_223_ = v_a_160_;
v___y_224_ = v_a_161_;
v___y_225_ = v_a_162_;
v___y_226_ = v_a_163_;
v___y_227_ = v_a_164_;
v___y_228_ = v_a_165_;
v___y_229_ = v_a_166_;
v___y_230_ = v_a_167_;
goto v___jp_219_;
}
}
v___jp_193_:
{
lean_object* v___x_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v___x_201_ = lean_nat_add(v_numParams_175_, v_i_176_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
v___x_202_ = l_Lean_Expr_getAppNumArgs(v_self_191_);
v___x_203_ = lean_nat_dec_lt(v___x_201_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_dec(v___x_202_);
lean_dec(v___x_201_);
lean_dec_ref(v___y_194_);
lean_dec_ref(v_self_191_);
v___x_204_ = lean_box(0);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
else
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___y_209_; uint8_t v___y_210_; 
v___x_206_ = lean_nat_sub(v___x_202_, v___x_201_);
lean_dec(v___x_201_);
lean_dec(v___x_202_);
v___x_207_ = lean_nat_sub(v___x_206_, v___x_177_);
lean_dec(v___x_206_);
v___x_208_ = l_Lean_Expr_getRevArg_x21(v_self_191_, v___x_207_);
lean_dec_ref(v_self_191_);
lean_inc_ref(v___x_208_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_208_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
lean_object* v___y_211_; uint8_t v___y_212_; 
lean_inc_ref(v___x_208_);
lean_inc_ref(v___y_194_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_194_, v___x_208_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_213_ = l_Lean_Meta_mkExpectedPropHint(v___y_209_, v___y_211_);
v___x_214_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v___y_194_, v___x_208_, v___x_213_, v___x_214_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_);
}
else
{
uint8_t v_tag_217_; 
lean_dec(v___y_209_);
lean_dec_ref(v___x_208_);
lean_dec_ref(v___y_194_);
v_tag_217_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_217_};
return _res;
}
}
else
{
uint8_t v_tag_218_; 
lean_dec_ref(v___x_208_);
lean_dec_ref(v___y_194_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_218_};
return _res;
}
}
}
v___jp_219_:
{
lean_object* v_toCold_231_; lean_object* v_options_232_; uint8_t v_hasTrace_233_; 
v_toCold_231_ = lean_ctor_get(v___y_229_, 0);
v_options_232_ = lean_ctor_get(v_toCold_231_, 2);
v_hasTrace_233_ = lean_ctor_get_uint8(v_options_232_, sizeof(void*)*1);
if (v_hasTrace_233_ == 0)
{
v___y_194_ = v_parentNew_220_;
v___y_195_ = v___y_221_;
v___y_196_ = v___y_223_;
v___y_197_ = v___y_227_;
v___y_198_ = v___y_228_;
v___y_199_ = v___y_229_;
v___y_200_ = v___y_230_;
goto v___jp_193_;
}
else
{
lean_object* v_inheritedTraceOptions_234_; lean_object* v___x_235_; lean_object* v___x_236_; uint8_t v___x_237_; 
v_inheritedTraceOptions_234_ = lean_ctor_get(v_toCold_231_, 11);
v___x_235_ = ((lean_object*)(l_Lean_Meta_Grind_propagateProjEq___closed__3));
v___x_236_ = lean_obj_once(&l_Lean_Meta_Grind_propagateProjEq___closed__6, &l_Lean_Meta_Grind_propagateProjEq___closed__6_once, _init_l_Lean_Meta_Grind_propagateProjEq___closed__6);
v___x_237_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_234_, v_options_232_, v___x_236_);
if (v___x_237_ == 0)
{
v___y_194_ = v_parentNew_220_;
v___y_195_ = v___y_221_;
v___y_196_ = v___y_223_;
v___y_197_ = v___y_227_;
v___y_198_ = v___y_228_;
v___y_199_ = v___y_229_;
v___y_200_ = v___y_230_;
goto v___jp_193_;
}
else
{
lean_object* v___y_238_; uint8_t v___y_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
lean_dec(v___y_238_);
lean_inc_ref(v_parentNew_220_);
v___x_240_ = l_Lean_MessageData_ofExpr(v_parentNew_220_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg(v___x_235_, v___x_240_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_dec(v___y_241_);
v___y_194_ = v_parentNew_220_;
v___y_195_ = v___y_221_;
v___y_196_ = v___y_223_;
v___y_197_ = v___y_227_;
v___y_198_ = v___y_228_;
v___y_199_ = v___y_229_;
v___y_200_ = v___y_230_;
goto v___jp_193_;
}
else
{
lean_dec_ref(v_parentNew_220_);
lean_dec_ref(v_self_191_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
struct lean_results_1 _res = {v___y_241_, v___y_242_};
return _res;
}
}
else
{
lean_dec_ref(v_parentNew_220_);
lean_dec_ref(v_self_191_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
struct lean_results_1 _res = {v___y_238_, v___y_239_};
return _res;
}
}
}
}
v___jp_243_:
{
lean_object* v___y_255_; uint8_t v___y_256_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_parent_157_, v___y_245_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
lean_dec_ref(v_parent_157_);
if (v___y_256_ == 0)
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = lean_box(0);
lean_inc_ref(v_parentNew_244_);
v___x_258_ = lean_grind_internalize(v_parentNew_244_, v___y_255_, v___x_257_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
if (lean_ptr_tag(v___x_258_) == 0)
{
lean_dec_ref_known(v___x_258_, 1);
v_parentNew_220_ = v_parentNew_244_;
v___y_221_ = v___y_245_;
v___y_222_ = v___y_246_;
v___y_223_ = v___y_247_;
v___y_224_ = v___y_248_;
v___y_225_ = v___y_249_;
v___y_226_ = v___y_250_;
v___y_227_ = v___y_251_;
v___y_228_ = v___y_252_;
v___y_229_ = v___y_253_;
v___y_230_ = v___y_254_;
goto v___jp_219_;
}
else
{
lean_dec_ref(v_parentNew_244_);
lean_dec_ref(v_self_191_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_258_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_258_);
lean_dec_ref(v___x_258_);
return _res;
}
}
else
{
uint8_t v_tag_259_; 
lean_dec_ref(v_parentNew_244_);
lean_dec_ref(v_self_191_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
v_tag_259_ = 1;
struct lean_results_1 _res = {v___y_255_, v_tag_259_};
return _res;
}
}
v___jp_260_:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
v___x_262_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_175_);
v___x_263_ = l_Array_toSubarray___redArg(v___y_261_, v___x_262_, v_numParams_175_);
v___x_264_ = ((lean_object*)(l_Lean_Meta_Grind_propagateProjEq___closed__7));
v___x_265_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_Grind_propagateProjEq_spec__2___redArg(v___x_263_, v___x_264_);
v___x_266_ = l_Lean_mkAppN(v___x_169_, v___x_265_);
lean_dec_ref(v___x_265_);
lean_inc_ref(v_self_191_);
v___x_267_ = l_Lean_Expr_app___override(v___x_266_, v_self_191_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_267_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
v_parentNew_244_ = v___y_268_;
v___y_245_ = v_a_158_;
v___y_246_ = v_a_159_;
v___y_247_ = v_a_160_;
v___y_248_ = v_a_161_;
v___y_249_ = v_a_162_;
v___y_250_ = v_a_163_;
v___y_251_ = v_a_164_;
v___y_252_ = v_a_165_;
v___y_253_ = v_a_166_;
v___y_254_ = v_a_167_;
goto v___jp_243_;
}
else
{
uint8_t v_tag_270_; 
lean_dec_ref(v_self_191_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec_ref(v_parent_157_);
v_tag_270_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_270_};
return _res;
}
}
}
else
{
uint8_t v_tag_286_; 
lean_dec_ref(v___x_188_);
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec(v_ctorName_174_);
lean_dec_ref_known(v___x_169_, 2);
lean_dec_ref(v_parent_157_);
v_tag_286_ = 1;
struct lean_results_1 _res = {v___y_189_, v_tag_286_};
return _res;
}
}
}
else
{
uint8_t v_tag_287_; 
lean_dec(v_i_176_);
lean_dec(v_numParams_175_);
lean_dec(v_ctorName_174_);
lean_dec_ref_known(v___x_169_, 2);
lean_dec_ref(v_parent_157_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_183_, v_tag_287_};
return _res;
}
}
}
else
{
lean_object* v___x_288_; uint8_t v_tag_289_; 
lean_dec(v___y_171_);
lean_dec_ref_known(v___x_169_, 2);
lean_dec_ref(v_parent_157_);
v___x_288_ = lean_box(0);
v_tag_289_ = 0;
struct lean_results_1 _res = {v___x_288_, v_tag_289_};
return _res;
}
}
else
{
lean_object* v___x_290_; uint8_t v_tag_291_; 
lean_dec_ref(v___x_169_);
lean_dec_ref(v_parent_157_);
v___x_290_ = lean_box(0);
v_tag_291_ = 0;
struct lean_results_1 _res = {v___x_290_, v_tag_291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateProjEq___boxed(lean_object* v_parent_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateProjEq(v_parent_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
lean_dec(v_a_302_);
lean_dec_ref(v_a_301_);
lean_dec(v_a_300_);
lean_dec_ref(v_a_299_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec(v_a_296_);
lean_dec_ref(v_a_295_);
lean_dec(v_a_294_);
lean_dec(v_a_293_);
return v_res_304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1(lean_object* v_cls_305_, lean_object* v_msg_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___redArg(v_cls_305_, v_msg_306_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1___boxed(lean_object* v_cls_320_, lean_object* v_msg_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_){
_start:
{
lean_object* v_res_333_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_propagateProjEq_spec__1(v_cls_320_, v_msg_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
v_res_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_333_, 0, _res.v0);
}
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec(v___y_322_);
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_Grind_propagateProjEq_spec__2(lean_object* v_inst_334_, lean_object* v_R_335_, lean_object* v_a_336_, lean_object* v_b_337_){
_start:
{
lean_object* v___x_338_; 
v___x_338_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Meta_Grind_propagateProjEq_spec__2___redArg(v_a_336_, v_b_337_);
return v___x_338_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Proj(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Proj(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Proj(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Proj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Proj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Proj(builtin);
}
#ifdef __cplusplus
}
#endif
