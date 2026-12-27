// Lean compiler output
// Module: Init.WFComputable
// Imports: public import Init.WF import Init.NotationExtra import Init.WFTactics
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
LEAN_EXPORT lean_object* l_Acc_wellFoundedRelation___redArg();
LEAN_EXPORT lean_object* l_Acc_wellFoundedRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Acc_wellFoundedRelation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_wfRel___redArg();
LEAN_EXPORT lean_object* l_Acc_wfRel___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Acc_wfRel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_recC___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_recC___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_recC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_recOnC___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_recOnC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_ndrecC___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_ndrecC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_ndrecOnC___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_ndrecOnC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_fixFC___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_fixFC___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_fixFC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_fixC___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_fixC___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_fixC(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Acc_wellFoundedRelation___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Acc_wellFoundedRelation___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Acc_wellFoundedRelation___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Acc_wellFoundedRelation(lean_object* v_00_u03b1_5_, lean_object* v_r_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_box(0);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Acc_wfRel___redArg(){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = lean_box(0);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Acc_wfRel___redArg___boxed(lean_object* v___dummy_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Acc_wfRel___redArg();
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Acc_wfRel(lean_object* v___y_12_, lean_object* v___y_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_box(0);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Acc_recC___redArg(lean_object* v_intro_15_, lean_object* v_a_16_){
_start:
{
lean_object* v___f_17_; lean_object* v___x_18_; 
lean_inc(v_intro_15_);
v___f_17_ = lean_alloc_closure((void*)(l_Acc_recC___redArg___lam__0), 3, 1);
lean_closure_set(v___f_17_, 0, v_intro_15_);
v___x_18_ = lean_apply_3(v_intro_15_, v_a_16_, lean_box(0), v___f_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Acc_recC___redArg___lam__0(lean_object* v_intro_19_, lean_object* v_x_20_, lean_object* v_hr_21_){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = l_Acc_recC___redArg(v_intro_19_, v_x_20_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Acc_recC(lean_object* v_00_u03b1_23_, lean_object* v_r_24_, lean_object* v_motive_25_, lean_object* v_intro_26_, lean_object* v_a_27_, lean_object* v_t_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Acc_recC___redArg(v_intro_26_, v_a_27_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Acc_recOnC___redArg(lean_object* v_a_30_, lean_object* v_intro_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Acc_recC___redArg(v_intro_31_, v_a_30_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Acc_recOnC(lean_object* v_00_u03b1_33_, lean_object* v_r_34_, lean_object* v_motive_35_, lean_object* v_a_36_, lean_object* v_t_37_, lean_object* v_intro_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Acc_recC___redArg(v_intro_38_, v_a_36_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Acc_ndrecC___redArg(lean_object* v_m_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Acc_recC___redArg(v_m_40_, v_a_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Acc_ndrecC(lean_object* v_00_u03b1_43_, lean_object* v_r_44_, lean_object* v_C_45_, lean_object* v_m_46_, lean_object* v_a_47_, lean_object* v_n_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Acc_recC___redArg(v_m_46_, v_a_47_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Acc_ndrecOnC___redArg(lean_object* v_a_50_, lean_object* v_m_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Acc_recC___redArg(v_m_51_, v_a_50_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Acc_ndrecOnC(lean_object* v_00_u03b1_53_, lean_object* v_r_54_, lean_object* v_C_55_, lean_object* v_a_56_, lean_object* v_n_57_, lean_object* v_m_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_Acc_recC___redArg(v_m_58_, v_a_56_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_fixFC___redArg(lean_object* v_F_60_, lean_object* v_x_61_){
_start:
{
lean_object* v___f_62_; lean_object* v___x_63_; 
lean_inc(v_F_60_);
v___f_62_ = lean_alloc_closure((void*)(l_WellFounded_fixFC___redArg___lam__0), 3, 1);
lean_closure_set(v___f_62_, 0, v_F_60_);
v___x_63_ = lean_apply_2(v_F_60_, v_x_61_, v___f_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_fixFC___redArg___lam__0(lean_object* v_F_64_, lean_object* v_y_65_, lean_object* v_h_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_WellFounded_fixFC___redArg(v_F_64_, v_y_65_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_fixFC(lean_object* v_00_u03b1_68_, lean_object* v_r_69_, lean_object* v_C_70_, lean_object* v_F_71_, lean_object* v_x_72_, lean_object* v_a_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_WellFounded_fixFC___redArg(v_F_71_, v_x_72_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_fixC___redArg(lean_object* v_F_75_, lean_object* v_x_76_){
_start:
{
lean_object* v___f_77_; lean_object* v___x_78_; 
lean_inc(v_F_75_);
v___f_77_ = lean_alloc_closure((void*)(l_WellFounded_fixC___redArg___lam__0), 3, 1);
lean_closure_set(v___f_77_, 0, v_F_75_);
v___x_78_ = lean_apply_2(v_F_75_, v_x_76_, v___f_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_fixC___redArg___lam__0(lean_object* v_F_79_, lean_object* v_y_80_, lean_object* v_x_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_WellFounded_fixC___redArg(v_F_79_, v_y_80_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_fixC(lean_object* v_00_u03b1_83_, lean_object* v_C_84_, lean_object* v_r_85_, lean_object* v_hwf_86_, lean_object* v_F_87_, lean_object* v_x_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = l_WellFounded_fixC___redArg(v_F_87_, v_x_88_);
return v___x_89_;
}
}
lean_object* runtime_initialize_Init_WF(uint8_t builtin);
lean_object* runtime_initialize_Init_NotationExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_WFComputable(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_WFComputable(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_WF(uint8_t builtin);
lean_object* initialize_Init_NotationExtra(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_WFComputable(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFComputable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_WFComputable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_WFComputable(builtin);
}
#ifdef __cplusplus
}
#endif
