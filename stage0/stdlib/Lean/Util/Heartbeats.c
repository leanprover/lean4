// Lean compiler output
// Module: Lean.Util.Heartbeats
// Imports: public import Lean.CoreM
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_IO_getNumHeartbeats___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_withHeartbeats___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_getNumHeartbeats___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_withHeartbeats___redArg___closed__0 = (const lean_object*)&l_Lean_withHeartbeats___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeartbeats(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_getMaxHeartbeats___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMaxHeartbeats___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMaxHeartbeats(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMaxHeartbeats___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getInitHeartbeats___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getInitHeartbeats___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getInitHeartbeats(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getInitHeartbeats___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getRemainingHeartbeats___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRemainingHeartbeats___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getRemainingHeartbeats(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRemainingHeartbeats___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_heartbeatsPercent___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_heartbeatsPercent___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_heartbeatsPercent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_heartbeatsPercent___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_reportOutOfHeartbeats___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_reportOutOfHeartbeats___closed__0 = (const lean_object*)&l_Lean_reportOutOfHeartbeats___closed__0_value;
static const lean_string_object l_Lean_reportOutOfHeartbeats___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 109, .m_capacity = 109, .m_length = 108, .m_data = "` stopped because it was running out of time.\nYou may get better results using `set_option maxHeartbeats 0`."};
static const lean_object* l_Lean_reportOutOfHeartbeats___closed__1 = (const lean_object*)&l_Lean_reportOutOfHeartbeats___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_reportOutOfHeartbeats(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_reportOutOfHeartbeats___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__0(lean_object* v_start_1_, lean_object* v_r_2_, lean_object* v_toPure_3_, lean_object* v_finish_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_5_ = lean_nat_sub(v_finish_4_, v_start_1_);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v_r_2_);
lean_ctor_set(v___x_6_, 1, v___x_5_);
v___x_7_ = lean_apply_2(v_toPure_3_, lean_box(0), v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__0___boxed(lean_object* v_start_8_, lean_object* v_r_9_, lean_object* v_toPure_10_, lean_object* v_finish_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_withHeartbeats___redArg___lam__0(v_start_8_, v_r_9_, v_toPure_10_, v_finish_11_);
lean_dec(v_finish_11_);
lean_dec(v_start_8_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__1(lean_object* v_start_13_, lean_object* v_toPure_14_, lean_object* v_toBind_15_, lean_object* v___x_16_, lean_object* v_r_17_){
_start:
{
lean_object* v___f_18_; lean_object* v___x_19_; 
v___f_18_ = lean_alloc_closure((void*)(l_Lean_withHeartbeats___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_18_, 0, v_start_13_);
lean_closure_set(v___f_18_, 1, v_r_17_);
lean_closure_set(v___f_18_, 2, v_toPure_14_);
v___x_19_ = lean_apply_4(v_toBind_15_, lean_box(0), lean_box(0), v___x_16_, v___f_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg___lam__2(lean_object* v_toPure_20_, lean_object* v_toBind_21_, lean_object* v___x_22_, lean_object* v_x_23_, lean_object* v_start_24_){
_start:
{
lean_object* v___f_25_; lean_object* v___x_26_; 
lean_inc(v_toBind_21_);
v___f_25_ = lean_alloc_closure((void*)(l_Lean_withHeartbeats___redArg___lam__1), 5, 4);
lean_closure_set(v___f_25_, 0, v_start_24_);
lean_closure_set(v___f_25_, 1, v_toPure_20_);
lean_closure_set(v___f_25_, 2, v_toBind_21_);
lean_closure_set(v___f_25_, 3, v___x_22_);
v___x_26_ = lean_apply_4(v_toBind_21_, lean_box(0), lean_box(0), v_x_23_, v___f_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeartbeats___redArg(lean_object* v_inst_28_, lean_object* v_inst_29_, lean_object* v_x_30_){
_start:
{
lean_object* v_toApplicative_31_; lean_object* v_toBind_32_; lean_object* v_toPure_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___f_36_; lean_object* v___x_37_; 
v_toApplicative_31_ = lean_ctor_get(v_inst_28_, 0);
lean_inc_ref(v_toApplicative_31_);
v_toBind_32_ = lean_ctor_get(v_inst_28_, 1);
lean_inc_n(v_toBind_32_, 2);
lean_dec_ref(v_inst_28_);
v_toPure_33_ = lean_ctor_get(v_toApplicative_31_, 1);
lean_inc(v_toPure_33_);
lean_dec_ref(v_toApplicative_31_);
v___x_34_ = ((lean_object*)(l_Lean_withHeartbeats___redArg___closed__0));
v___x_35_ = lean_apply_2(v_inst_29_, lean_box(0), v___x_34_);
lean_inc(v___x_35_);
v___f_36_ = lean_alloc_closure((void*)(l_Lean_withHeartbeats___redArg___lam__2), 5, 4);
lean_closure_set(v___f_36_, 0, v_toPure_33_);
lean_closure_set(v___f_36_, 1, v_toBind_32_);
lean_closure_set(v___f_36_, 2, v___x_35_);
lean_closure_set(v___f_36_, 3, v_x_30_);
v___x_37_ = lean_apply_4(v_toBind_32_, lean_box(0), lean_box(0), v___x_35_, v___f_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_withHeartbeats(lean_object* v_m_38_, lean_object* v_00_u03b1_39_, lean_object* v_inst_40_, lean_object* v_inst_41_, lean_object* v_x_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_withHeartbeats___redArg(v_inst_40_, v_inst_41_, v_x_42_);
return v___x_43_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMaxHeartbeats___redArg(lean_object* v_a_44_){
_start:
{
lean_object* v_toCold_46_; lean_object* v_maxHeartbeats_47_; uint8_t v_tag_48_; 
v_toCold_46_ = lean_ctor_get(v_a_44_, 0);
v_maxHeartbeats_47_ = lean_ctor_get(v_toCold_46_, 7);
v_tag_48_ = 0;
lean_inc(v_maxHeartbeats_47_);
struct lean_results_1 _res = {v_maxHeartbeats_47_, v_tag_48_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMaxHeartbeats___redArg___boxed(lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l_Lean_getMaxHeartbeats___redArg(v_a_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec_ref(v_a_49_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMaxHeartbeats(lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
return l_Lean_getMaxHeartbeats___redArg(v_a_52_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMaxHeartbeats___boxed(lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_getMaxHeartbeats(v_a_57_, v_a_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getInitHeartbeats___redArg(lean_object* v_a_61_){
_start:
{
lean_object* v_toCold_63_; lean_object* v_initHeartbeats_64_; uint8_t v_tag_65_; 
v_toCold_63_ = lean_ctor_get(v_a_61_, 0);
v_initHeartbeats_64_ = lean_ctor_get(v_toCold_63_, 6);
v_tag_65_ = 0;
lean_inc(v_initHeartbeats_64_);
struct lean_results_1 _res = {v_initHeartbeats_64_, v_tag_65_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getInitHeartbeats___redArg___boxed(lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l_Lean_getInitHeartbeats___redArg(v_a_66_);
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
lean_dec_ref(v_a_66_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getInitHeartbeats(lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
return l_Lean_getInitHeartbeats___redArg(v_a_69_);
}
}
LEAN_EXPORT lean_object* l_Lean_getInitHeartbeats___boxed(lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v_res_77_; 
{
struct lean_results_1 _res = l_Lean_getInitHeartbeats(v_a_74_, v_a_75_);
v_res_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_77_, 0, _res.v0);
}
lean_dec(v_a_75_);
lean_dec_ref(v_a_74_);
return v_res_77_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getRemainingHeartbeats___redArg(lean_object* v_a_78_){
_start:
{
lean_object* v___y_80_; uint8_t v___y_81_; lean_object* v___x_82_; lean_object* v___y_83_; uint8_t v___y_84_; lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v_tag_87_; 
{
struct lean_results_1 _res = l_Lean_getMaxHeartbeats___redArg(v_a_78_);
v___y_80_ = _res.v0;
v___y_81_ = _res.v1;
}
v___x_82_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_getInitHeartbeats___redArg(v_a_78_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
v___x_85_ = lean_nat_sub(v___x_82_, v___y_83_);
lean_dec(v___y_83_);
lean_dec(v___x_82_);
v___x_86_ = lean_nat_sub(v___y_80_, v___x_85_);
lean_dec(v___x_85_);
lean_dec(v___y_80_);
v_tag_87_ = 0;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getRemainingHeartbeats___redArg___boxed(lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_getRemainingHeartbeats___redArg(v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec_ref(v_a_88_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getRemainingHeartbeats(lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
return l_Lean_getRemainingHeartbeats___redArg(v_a_91_);
}
}
LEAN_EXPORT lean_object* l_Lean_getRemainingHeartbeats___boxed(lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_getRemainingHeartbeats(v_a_96_, v_a_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_heartbeatsPercent___redArg(lean_object* v_a_100_){
_start:
{
lean_object* v___x_102_; lean_object* v___y_103_; uint8_t v___y_104_; lean_object* v___y_105_; uint8_t v___y_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v_tag_111_; 
v___x_102_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_getInitHeartbeats___redArg(v_a_100_);
v___y_103_ = _res.v0;
v___y_104_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_getMaxHeartbeats___redArg(v_a_100_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
v___x_107_ = lean_nat_sub(v___x_102_, v___y_103_);
lean_dec(v___y_103_);
lean_dec(v___x_102_);
v___x_108_ = lean_unsigned_to_nat(100u);
v___x_109_ = lean_nat_mul(v___x_107_, v___x_108_);
lean_dec(v___x_107_);
v___x_110_ = lean_nat_div(v___x_109_, v___y_105_);
lean_dec(v___y_105_);
lean_dec(v___x_109_);
v_tag_111_ = 0;
struct lean_results_1 _res = {v___x_110_, v_tag_111_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_heartbeatsPercent___redArg___boxed(lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l_Lean_heartbeatsPercent___redArg(v_a_112_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec_ref(v_a_112_);
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_heartbeatsPercent(lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
return l_Lean_heartbeatsPercent___redArg(v_a_115_);
}
}
LEAN_EXPORT lean_object* l_Lean_heartbeatsPercent___boxed(lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l_Lean_heartbeatsPercent(v_a_120_, v_a_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
return v_res_123_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0(uint8_t v_suppressElabErrors_132_, lean_object* v_x_133_){
_start:
{
if (lean_obj_tag(v_x_133_) == 1)
{
lean_object* v_pre_134_; 
v_pre_134_ = lean_ctor_get(v_x_133_, 0);
switch(lean_obj_tag(v_pre_134_))
{
case 1:
{
lean_object* v_pre_135_; 
v_pre_135_ = lean_ctor_get(v_pre_134_, 0);
switch(lean_obj_tag(v_pre_135_))
{
case 0:
{
lean_object* v_str_136_; lean_object* v_str_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v_str_136_ = lean_ctor_get(v_x_133_, 1);
v_str_137_ = lean_ctor_get(v_pre_134_, 1);
v___x_138_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__0));
v___x_139_ = lean_string_dec_eq(v_str_137_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; uint8_t v___x_141_; 
v___x_140_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__1));
v___x_141_ = lean_string_dec_eq(v_str_137_, v___x_140_);
if (v___x_141_ == 0)
{
return v___x_141_;
}
else
{
lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__2));
v___x_143_ = lean_string_dec_eq(v_str_136_, v___x_142_);
if (v___x_143_ == 0)
{
return v___x_143_;
}
else
{
return v_suppressElabErrors_132_;
}
}
}
else
{
lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_144_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__3));
v___x_145_ = lean_string_dec_eq(v_str_136_, v___x_144_);
if (v___x_145_ == 0)
{
return v___x_145_;
}
else
{
return v_suppressElabErrors_132_;
}
}
}
case 1:
{
lean_object* v_pre_146_; 
v_pre_146_ = lean_ctor_get(v_pre_135_, 0);
if (lean_obj_tag(v_pre_146_) == 0)
{
lean_object* v_str_147_; lean_object* v_str_148_; lean_object* v_str_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v_str_147_ = lean_ctor_get(v_x_133_, 1);
v_str_148_ = lean_ctor_get(v_pre_134_, 1);
v_str_149_ = lean_ctor_get(v_pre_135_, 1);
v___x_150_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__4));
v___x_151_ = lean_string_dec_eq(v_str_149_, v___x_150_);
if (v___x_151_ == 0)
{
return v___x_151_;
}
else
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__5));
v___x_153_ = lean_string_dec_eq(v_str_148_, v___x_152_);
if (v___x_153_ == 0)
{
return v___x_153_;
}
else
{
lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_154_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__6));
v___x_155_ = lean_string_dec_eq(v_str_147_, v___x_154_);
if (v___x_155_ == 0)
{
return v___x_155_;
}
else
{
return v_suppressElabErrors_132_;
}
}
}
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
default: 
{
uint8_t v___x_157_; 
v___x_157_ = 0;
return v___x_157_;
}
}
}
case 0:
{
lean_object* v_str_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v_str_158_ = lean_ctor_get(v_x_133_, 1);
v___x_159_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___closed__7));
v___x_160_ = lean_string_dec_eq(v_str_158_, v___x_159_);
if (v___x_160_ == 0)
{
return v___x_160_;
}
else
{
return v_suppressElabErrors_132_;
}
}
default: 
{
uint8_t v___x_161_; 
v___x_161_ = 0;
return v___x_161_;
}
}
}
else
{
uint8_t v___x_162_; 
v___x_162_ = 0;
return v___x_162_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___boxed(lean_object* v_suppressElabErrors_163_, lean_object* v_x_164_){
_start:
{
uint8_t v_suppressElabErrors_boxed_165_; uint8_t v_res_166_; lean_object* v_r_167_; 
v_suppressElabErrors_boxed_165_ = lean_unbox(v_suppressElabErrors_163_);
v_res_166_ = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0(v_suppressElabErrors_boxed_165_, v_x_164_);
lean_dec(v_x_164_);
v_r_167_ = lean_box(v_res_166_);
return v_r_167_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__2(lean_object* v_opts_168_, lean_object* v_opt_169_){
_start:
{
lean_object* v_name_170_; lean_object* v_defValue_171_; lean_object* v_map_172_; lean_object* v___x_173_; 
v_name_170_ = lean_ctor_get(v_opt_169_, 0);
v_defValue_171_ = lean_ctor_get(v_opt_169_, 1);
v_map_172_ = lean_ctor_get(v_opts_168_, 0);
v___x_173_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_172_, v_name_170_);
if (!lean_is_scalar(v___x_173_))
{
lean_object* v_val_175_; 
v_val_175_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_val_175_);
lean_dec_ref_known(v___x_173_, 1);
if (lean_obj_tag(v_val_175_) == 1)
{
uint8_t v_v_176_; 
v_v_176_ = lean_ctor_get_uint8(v_val_175_, 0);
lean_dec_ref_known(v_val_175_, 0);
return v_v_176_;
}
else
{
uint8_t v___x_177_; 
lean_dec(v_val_175_);
v___x_177_ = lean_unbox(v_defValue_171_);
return v___x_177_;
}
}
else
{
uint8_t v___x_174_; 
v___x_174_ = lean_unbox(v_defValue_171_);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__2___boxed(lean_object* v_opts_178_, lean_object* v_opt_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__2(v_opts_178_, v_opt_179_);
lean_dec_ref(v_opt_179_);
lean_dec_ref(v_opts_178_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_182_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__0);
v___x_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_185_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1);
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
lean_ctor_set(v___x_187_, 2, v___x_186_);
lean_ctor_set(v___x_187_, 3, v___x_186_);
lean_ctor_set(v___x_187_, 4, v___x_185_);
lean_ctor_set(v___x_187_, 5, v___x_185_);
lean_ctor_set(v___x_187_, 6, v___x_185_);
lean_ctor_set(v___x_187_, 7, v___x_185_);
lean_ctor_set(v___x_187_, 8, v___x_185_);
lean_ctor_set(v___x_187_, 9, v___x_185_);
lean_ctor_set(v___x_187_, 10, v___x_185_);
return v___x_187_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_188_ = lean_unsigned_to_nat(32u);
v___x_189_ = lean_mk_empty_array_with_capacity(v___x_188_);
v___x_190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
size_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_191_ = ((size_t)5ULL);
v___x_192_ = lean_unsigned_to_nat(0u);
v___x_193_ = lean_unsigned_to_nat(32u);
v___x_194_ = lean_mk_empty_array_with_capacity(v___x_193_);
v___x_195_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__3);
v___x_196_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_196_, 0, v___x_195_);
lean_ctor_set(v___x_196_, 1, v___x_194_);
lean_ctor_set(v___x_196_, 2, v___x_192_);
lean_ctor_set(v___x_196_, 3, v___x_192_);
lean_ctor_set_usize(v___x_196_, 4, v___x_191_);
return v___x_196_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__5(void){
_start:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_197_ = lean_box(1);
v___x_198_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__4);
v___x_199_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__1);
v___x_200_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___x_198_);
lean_ctor_set(v___x_200_, 2, v___x_197_);
return v___x_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1(lean_object* v_msgData_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v___x_205_; lean_object* v_toCold_206_; lean_object* v_env_207_; lean_object* v_options_208_; uint8_t v___x_209_; lean_object* v_env_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v_tag_215_; 
v___x_205_ = lean_st_ref_get(v___y_203_);
v_toCold_206_ = lean_ctor_get(v___y_202_, 0);
v_env_207_ = lean_ctor_get(v___x_205_, 0);
lean_inc_ref(v_env_207_);
lean_dec(v___x_205_);
v_options_208_ = lean_ctor_get(v_toCold_206_, 2);
v___x_209_ = 0;
v_env_210_ = l_Lean_Environment_setRecordingDeps(v_env_207_, v___x_209_);
v___x_211_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__2);
v___x_212_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___closed__5);
lean_inc_ref(v_options_208_);
v___x_213_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_213_, 0, v_env_210_);
lean_ctor_set(v___x_213_, 1, v___x_211_);
lean_ctor_set(v___x_213_, 2, v___x_212_);
lean_ctor_set(v___x_213_, 3, v_options_208_);
v___x_214_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v_msgData_201_);
v_tag_215_ = 0;
struct lean_results_1 _res = {v___x_214_, v_tag_215_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_res_220_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1(v_msgData_216_, v___y_217_, v___y_218_);
v_res_220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_220_, 0, _res.v0);
}
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
return v_res_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0(lean_object* v_ref_222_, lean_object* v_msgData_223_, uint8_t v_severity_224_, uint8_t v_isSilent_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; uint8_t v___y_234_; lean_object* v___y_235_; uint8_t v___y_236_; lean_object* v_toCold_237_; lean_object* v___y_238_; lean_object* v___y_267_; lean_object* v___y_268_; uint8_t v___y_269_; uint8_t v___y_270_; uint8_t v___y_271_; lean_object* v___y_272_; lean_object* v___y_273_; lean_object* v___y_274_; uint8_t v___y_288_; lean_object* v___y_289_; lean_object* v___y_290_; lean_object* v___y_291_; uint8_t v___y_292_; uint8_t v___y_293_; lean_object* v___y_294_; uint8_t v___y_298_; uint8_t v___y_299_; uint8_t v___x_309_; uint8_t v___y_311_; uint8_t v___x_317_; 
v___x_309_ = 2;
v___x_317_ = l_Lean_instBEqMessageSeverity_beq(v_severity_224_, v___x_309_);
if (v___x_317_ == 0)
{
v___y_311_ = v___x_317_;
goto v___jp_310_;
}
else
{
uint8_t v___x_318_; 
lean_inc_ref(v_msgData_223_);
v___x_318_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_223_);
if (v___x_318_ == 0)
{
v___y_311_ = v___x_318_;
goto v___jp_310_;
}
else
{
lean_object* v___x_319_; uint8_t v_tag_320_; 
lean_dec_ref(v_msgData_223_);
v___x_319_ = lean_box(0);
v_tag_320_ = 0;
struct lean_results_1 _res = {v___x_319_, v_tag_320_};
return _res;
}
}
v___jp_229_:
{
lean_object* v_currNamespace_239_; lean_object* v_openDecls_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v_env_245_; lean_object* v_nextMacroScope_246_; lean_object* v_ngen_247_; lean_object* v_auxDeclNGen_248_; lean_object* v_traceState_249_; lean_object* v_cache_250_; lean_object* v_recordedDeps_251_; lean_object* v_messages_252_; lean_object* v_infoState_253_; lean_object* v_snapshotTasks_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_265_; 
v_currNamespace_239_ = lean_ctor_get(v_toCold_237_, 4);
v_openDecls_240_ = lean_ctor_get(v_toCold_237_, 5);
lean_inc(v_openDecls_240_);
lean_inc(v_currNamespace_239_);
v___x_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_241_, 0, v_currNamespace_239_);
lean_ctor_set(v___x_241_, 1, v_openDecls_240_);
v___x_242_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
lean_ctor_set(v___x_242_, 1, v___y_231_);
lean_inc_ref(v___y_235_);
lean_inc_ref(v___y_230_);
v___x_243_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_243_, 0, v___y_230_);
lean_ctor_set(v___x_243_, 1, v___y_233_);
lean_ctor_set(v___x_243_, 2, v___y_232_);
lean_ctor_set(v___x_243_, 3, v___y_235_);
lean_ctor_set(v___x_243_, 4, v___x_242_);
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*5, v___y_234_);
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*5 + 1, v___y_236_);
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*5 + 2, v_isSilent_225_);
v___x_244_ = lean_st_ref_take(v___y_238_);
v_env_245_ = lean_ctor_get(v___x_244_, 0);
v_nextMacroScope_246_ = lean_ctor_get(v___x_244_, 1);
v_ngen_247_ = lean_ctor_get(v___x_244_, 2);
v_auxDeclNGen_248_ = lean_ctor_get(v___x_244_, 3);
v_traceState_249_ = lean_ctor_get(v___x_244_, 4);
v_cache_250_ = lean_ctor_get(v___x_244_, 5);
v_recordedDeps_251_ = lean_ctor_get(v___x_244_, 6);
v_messages_252_ = lean_ctor_get(v___x_244_, 7);
v_infoState_253_ = lean_ctor_get(v___x_244_, 8);
v_snapshotTasks_254_ = lean_ctor_get(v___x_244_, 9);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_244_);
if (v_isSharedCheck_265_ == 0)
{
v___x_256_ = v___x_244_;
v_isShared_257_ = v_isSharedCheck_265_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_snapshotTasks_254_);
lean_inc(v_infoState_253_);
lean_inc(v_messages_252_);
lean_inc(v_recordedDeps_251_);
lean_inc(v_cache_250_);
lean_inc(v_traceState_249_);
lean_inc(v_auxDeclNGen_248_);
lean_inc(v_ngen_247_);
lean_inc(v_nextMacroScope_246_);
lean_inc(v_env_245_);
lean_dec(v___x_244_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_265_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_258_ = lean_box(0);
v___x_259_ = l_Lean_MessageLog_add(v___x_243_, v_messages_252_);
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 7, v___x_259_);
v___x_261_ = v___x_256_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_env_245_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_nextMacroScope_246_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_ngen_247_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v_auxDeclNGen_248_);
lean_ctor_set(v_reuseFailAlloc_264_, 4, v_traceState_249_);
lean_ctor_set(v_reuseFailAlloc_264_, 5, v_cache_250_);
lean_ctor_set(v_reuseFailAlloc_264_, 6, v_recordedDeps_251_);
lean_ctor_set(v_reuseFailAlloc_264_, 7, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_264_, 8, v_infoState_253_);
lean_ctor_set(v_reuseFailAlloc_264_, 9, v_snapshotTasks_254_);
v___x_261_ = v_reuseFailAlloc_264_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_262_; uint8_t v_tag_263_; 
v___x_262_ = lean_st_ref_put(v___y_238_, v___x_261_);
v_tag_263_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_263_};
return _res;
}
}
}
v___jp_266_:
{
lean_object* v_fileName_275_; lean_object* v_fileMap_276_; lean_object* v___x_277_; lean_object* v___y_278_; uint8_t v___y_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v_fileName_275_ = lean_ctor_get(v___y_273_, 0);
v_fileMap_276_ = lean_ctor_get(v___y_273_, 1);
v___x_277_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_223_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__1(v___x_277_, v___y_226_, v___y_227_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_276_, 2);
v___x_280_ = l_Lean_FileMap_toPosition(v_fileMap_276_, v___y_272_);
lean_dec(v___y_272_);
v___x_281_ = l_Lean_FileMap_toPosition(v_fileMap_276_, v___y_274_);
lean_dec(v___y_274_);
v___x_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
v___x_283_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___closed__0));
if (v___y_269_ == 0)
{
lean_dec_ref(v___y_267_);
v___y_230_ = v_fileName_275_;
v___y_231_ = v___y_278_;
v___y_232_ = v___x_282_;
v___y_233_ = v___x_280_;
v___y_234_ = v___y_270_;
v___y_235_ = v___x_283_;
v___y_236_ = v___y_271_;
v_toCold_237_ = v___y_268_;
v___y_238_ = v___y_227_;
goto v___jp_229_;
}
else
{
uint8_t v___x_284_; 
lean_inc(v___y_278_);
v___x_284_ = l_Lean_MessageData_hasTag(v___y_267_, v___y_278_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; uint8_t v_tag_286_; 
lean_dec_ref_known(v___x_282_, 1);
lean_dec_ref(v___x_280_);
lean_dec(v___y_278_);
v___x_285_ = lean_box(0);
v_tag_286_ = 0;
struct lean_results_1 _res = {v___x_285_, v_tag_286_};
return _res;
}
else
{
v___y_230_ = v_fileName_275_;
v___y_231_ = v___y_278_;
v___y_232_ = v___x_282_;
v___y_233_ = v___x_280_;
v___y_234_ = v___y_270_;
v___y_235_ = v___x_283_;
v___y_236_ = v___y_271_;
v_toCold_237_ = v___y_268_;
v___y_238_ = v___y_227_;
goto v___jp_229_;
}
}
}
v___jp_287_:
{
lean_object* v___x_295_; 
v___x_295_ = l_Lean_Syntax_getTailPos_x3f(v___y_291_, v___y_292_);
lean_dec(v___y_291_);
if (!lean_is_scalar(v___x_295_))
{
lean_object* v_val_296_; 
v_val_296_ = lean_ctor_get(v___x_295_, 0);
lean_inc(v_val_296_);
lean_dec_ref_known(v___x_295_, 1);
v___y_267_ = v___y_289_;
v___y_268_ = v___y_290_;
v___y_269_ = v___y_288_;
v___y_270_ = v___y_292_;
v___y_271_ = v___y_293_;
v___y_272_ = v___y_294_;
v___y_273_ = v___y_290_;
v___y_274_ = v_val_296_;
goto v___jp_266_;
}
else
{
lean_inc(v___y_294_);
v___y_267_ = v___y_289_;
v___y_268_ = v___y_290_;
v___y_269_ = v___y_288_;
v___y_270_ = v___y_292_;
v___y_271_ = v___y_293_;
v___y_272_ = v___y_294_;
v___y_273_ = v___y_290_;
v___y_274_ = v___y_294_;
goto v___jp_266_;
}
}
v___jp_297_:
{
lean_object* v_toCold_300_; lean_object* v_ref_301_; uint8_t v_suppressElabErrors_302_; lean_object* v___x_303_; lean_object* v___f_304_; lean_object* v_ref_305_; lean_object* v___x_306_; 
v_toCold_300_ = lean_ctor_get(v___y_226_, 0);
v_ref_301_ = lean_ctor_get(v___y_226_, 2);
v_suppressElabErrors_302_ = lean_ctor_get_uint8(v___y_226_, sizeof(void*)*3 + 2);
v___x_303_ = lean_box(v_suppressElabErrors_302_);
v___f_304_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_304_, 0, v___x_303_);
v_ref_305_ = l_Lean_replaceRef(v_ref_222_, v_ref_301_);
v___x_306_ = l_Lean_Syntax_getPos_x3f(v_ref_305_, v___y_298_);
if (!lean_is_scalar(v___x_306_))
{
lean_object* v_val_308_; 
v_val_308_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_val_308_);
lean_dec_ref_known(v___x_306_, 1);
v___y_288_ = v_suppressElabErrors_302_;
v___y_289_ = v___f_304_;
v___y_290_ = v_toCold_300_;
v___y_291_ = v_ref_305_;
v___y_292_ = v___y_298_;
v___y_293_ = v___y_299_;
v___y_294_ = v_val_308_;
goto v___jp_287_;
}
else
{
lean_object* v___x_307_; 
v___x_307_ = lean_unsigned_to_nat(0u);
v___y_288_ = v_suppressElabErrors_302_;
v___y_289_ = v___f_304_;
v___y_290_ = v_toCold_300_;
v___y_291_ = v_ref_305_;
v___y_292_ = v___y_298_;
v___y_293_ = v___y_299_;
v___y_294_ = v___x_307_;
goto v___jp_287_;
}
}
v___jp_310_:
{
uint8_t v___x_312_; uint8_t v___x_313_; 
v___x_312_ = 1;
v___x_313_ = l_Lean_instBEqMessageSeverity_beq(v_severity_224_, v___x_312_);
if (v___x_313_ == 0)
{
v___y_298_ = v___y_311_;
v___y_299_ = v_severity_224_;
goto v___jp_297_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_226_);
v___x_315_ = l_Lean_warningAsError;
v___x_316_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0_spec__2(v___x_314_, v___x_315_);
lean_dec_ref(v___x_314_);
if (v___x_316_ == 0)
{
v___y_298_ = v___y_311_;
v___y_299_ = v_severity_224_;
goto v___jp_297_;
}
else
{
v___y_298_ = v___y_311_;
v___y_299_ = v___x_309_;
goto v___jp_297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0___boxed(lean_object* v_ref_321_, lean_object* v_msgData_322_, lean_object* v_severity_323_, lean_object* v_isSilent_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
uint8_t v_severity_boxed_328_; uint8_t v_isSilent_boxed_329_; lean_object* v_res_330_; 
v_severity_boxed_328_ = lean_unbox(v_severity_323_);
v_isSilent_boxed_329_ = lean_unbox(v_isSilent_324_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0(v_ref_321_, v_msgData_322_, v_severity_boxed_328_, v_isSilent_boxed_329_, v___y_325_, v___y_326_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v_ref_321_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0(lean_object* v_ref_331_, lean_object* v_msgData_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
uint8_t v___x_336_; uint8_t v___x_337_; 
v___x_336_ = 0;
v___x_337_ = 0;
return l_Lean_logAt___at___00Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0_spec__0(v_ref_331_, v_msgData_332_, v___x_336_, v___x_337_, v___y_333_, v___y_334_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0___boxed(lean_object* v_ref_340_, lean_object* v_msgData_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
lean_object* v_res_345_; 
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0(v_ref_340_, v_msgData_341_, v___y_342_, v___y_343_);
v_res_345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_345_, 0, _res.v0);
}
lean_dec(v___y_343_);
lean_dec_ref(v___y_342_);
lean_dec(v_ref_340_);
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_reportOutOfHeartbeats(lean_object* v_tac_348_, lean_object* v_stx_349_, lean_object* v_threshold_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___y_354_; uint8_t v___y_355_; uint8_t v___x_356_; 
{
struct lean_results_1 _res = l_Lean_heartbeatsPercent___redArg(v_a_351_);
v___y_354_ = _res.v0;
v___y_355_ = _res.v1;
}
v___x_356_ = lean_nat_dec_le(v_threshold_350_, v___y_354_);
lean_dec(v___y_354_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; uint8_t v_tag_358_; 
lean_dec(v_tac_348_);
v___x_357_ = lean_box(0);
v_tag_358_ = 0;
struct lean_results_1 _res = {v___x_357_, v_tag_358_};
return _res;
}
else
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_359_ = ((lean_object*)(l_Lean_reportOutOfHeartbeats___closed__0));
v___x_360_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_tac_348_, v___x_356_);
v___x_361_ = lean_string_append(v___x_359_, v___x_360_);
lean_dec_ref(v___x_360_);
v___x_362_ = ((lean_object*)(l_Lean_reportOutOfHeartbeats___closed__1));
v___x_363_ = lean_string_append(v___x_361_, v___x_362_);
v___x_364_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
v___x_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
return l_Lean_logInfoAt___at___00Lean_reportOutOfHeartbeats_spec__0(v_stx_349_, v___x_365_, v_a_351_, v_a_352_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_reportOutOfHeartbeats___boxed(lean_object* v_tac_368_, lean_object* v_stx_369_, lean_object* v_threshold_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_res_374_; 
{
struct lean_results_1 _res = l_Lean_reportOutOfHeartbeats(v_tac_368_, v_stx_369_, v_threshold_370_, v_a_371_, v_a_372_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v_a_372_);
lean_dec_ref(v_a_371_);
lean_dec(v_threshold_370_);
lean_dec(v_stx_369_);
return v_res_374_;
}
}
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_Heartbeats(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_Heartbeats(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_CoreM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_Heartbeats(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Heartbeats(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_Heartbeats(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_Heartbeats(builtin);
}
#ifdef __cplusplus
}
#endif
