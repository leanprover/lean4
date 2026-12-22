// Lean compiler output
// Module: Std.Do.WP.Monad
// Imports: public import Std.Do.WP.Basic import all Std.Do.WP.Basic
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
lean_object* l_Std_Do_Id_instWP___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_Except_instWP___aux__1(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_StateT_instWP___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_ExceptT_instWP___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_ReaderT_instWP___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_OptionT_instWP___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Do_Reader_instWP___redArg();
lean_object* l_Std_Do_EStateM_instWP___redArg();
lean_object* l_Std_Do_Option_instWP___aux__1(lean_object*, lean_object*);
lean_object* l_Std_Do_State_instWP___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Do_Id_instWPMonad___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Do_Id_instWP___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Do_Id_instWPMonad___closed__0 = (const lean_object*)&l_Std_Do_Id_instWPMonad___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Do_Id_instWPMonad = (const lean_object*)&l_Std_Do_Id_instWPMonad___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Do_StateT_instWPMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StateT_instWPMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StateT_instWPMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_ReaderT_instWPMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_ReaderT_instWPMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_ReaderT_instWPMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_ExceptT_instWPMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_ExceptT_instWPMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_ExceptT_instWPMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_OptionT_instWPMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_OptionT_instWPMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_OptionT_instWPMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Do_EStateM_instWPMonad___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Do_EStateM_instWPMonad___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_Do_EStateM_instWPMonad___redArg();
LEAN_EXPORT lean_object* l_Std_Do_EStateM_instWPMonad___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_EStateM_instWPMonad(lean_object*, lean_object*);
static const lean_closure_object l_Std_Do_Except_instWPMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Do_Except_instWP___aux__1, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Do_Except_instWPMonad___redArg___closed__0 = (const lean_object*)&l_Std_Do_Except_instWPMonad___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Do_Except_instWPMonad___redArg();
LEAN_EXPORT lean_object* l_Std_Do_Except_instWPMonad___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Except_instWPMonad(lean_object*);
static const lean_closure_object l_Std_Do_Option_instWPMonad___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Do_Option_instWP___aux__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Do_Option_instWPMonad___closed__0 = (const lean_object*)&l_Std_Do_Option_instWPMonad___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Do_Option_instWPMonad = (const lean_object*)&l_Std_Do_Option_instWPMonad___closed__0_value;
static const lean_closure_object l_Std_Do_State_instWPMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Do_State_instWP___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Do_State_instWPMonad___redArg___closed__0 = (const lean_object*)&l_Std_Do_State_instWPMonad___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Do_State_instWPMonad___redArg();
LEAN_EXPORT lean_object* l_Std_Do_State_instWPMonad___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_State_instWPMonad(lean_object*);
static lean_once_cell_t l_Std_Do_Reader_instWPMonad___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Do_Reader_instWPMonad___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_Do_Reader_instWPMonad___redArg();
LEAN_EXPORT lean_object* l_Std_Do_Reader_instWPMonad___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_Reader_instWPMonad(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_StateT_instWPMonad___redArg(lean_object* v_inst_3_){
_start:
{
lean_object* v___f_4_; 
v___f_4_ = lean_alloc_closure((void*)(l_Std_Do_StateT_instWP___redArg___lam__1), 4, 1);
lean_closure_set(v___f_4_, 0, v_inst_3_);
return v___f_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StateT_instWPMonad(lean_object* v_m_5_, lean_object* v_ps_6_, lean_object* v_00_u03c3_7_, lean_object* v_inst_8_, lean_object* v_inst_9_){
_start:
{
lean_object* v___f_10_; 
v___f_10_ = lean_alloc_closure((void*)(l_Std_Do_StateT_instWP___redArg___lam__1), 4, 1);
lean_closure_set(v___f_10_, 0, v_inst_9_);
return v___f_10_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_StateT_instWPMonad___boxed(lean_object* v_m_11_, lean_object* v_ps_12_, lean_object* v_00_u03c3_13_, lean_object* v_inst_14_, lean_object* v_inst_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_Std_Do_StateT_instWPMonad(v_m_11_, v_ps_12_, v_00_u03c3_13_, v_inst_14_, v_inst_15_);
lean_dec_ref(v_inst_14_);
lean_dec(v_ps_12_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_ReaderT_instWPMonad___redArg(lean_object* v_ps_17_, lean_object* v_inst_18_){
_start:
{
lean_object* v___f_19_; 
v___f_19_ = lean_alloc_closure((void*)(l_Std_Do_ReaderT_instWP___redArg___lam__2), 5, 2);
lean_closure_set(v___f_19_, 0, v_inst_18_);
lean_closure_set(v___f_19_, 1, v_ps_17_);
return v___f_19_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_ReaderT_instWPMonad(lean_object* v_m_20_, lean_object* v_ps_21_, lean_object* v_00_u03c1_22_, lean_object* v_inst_23_, lean_object* v_inst_24_){
_start:
{
lean_object* v___f_25_; 
v___f_25_ = lean_alloc_closure((void*)(l_Std_Do_ReaderT_instWP___redArg___lam__2), 5, 2);
lean_closure_set(v___f_25_, 0, v_inst_24_);
lean_closure_set(v___f_25_, 1, v_ps_21_);
return v___f_25_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_ReaderT_instWPMonad___boxed(lean_object* v_m_26_, lean_object* v_ps_27_, lean_object* v_00_u03c1_28_, lean_object* v_inst_29_, lean_object* v_inst_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Std_Do_ReaderT_instWPMonad(v_m_26_, v_ps_27_, v_00_u03c1_28_, v_inst_29_, v_inst_30_);
lean_dec_ref(v_inst_29_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_ExceptT_instWPMonad___redArg(lean_object* v_inst_32_){
_start:
{
lean_object* v___f_33_; 
v___f_33_ = lean_alloc_closure((void*)(l_Std_Do_ExceptT_instWP___redArg___lam__0), 4, 1);
lean_closure_set(v___f_33_, 0, v_inst_32_);
return v___f_33_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_ExceptT_instWPMonad(lean_object* v_m_34_, lean_object* v_ps_35_, lean_object* v_00_u03b5_36_, lean_object* v_inst_37_, lean_object* v_inst_38_){
_start:
{
lean_object* v___f_39_; 
v___f_39_ = lean_alloc_closure((void*)(l_Std_Do_ExceptT_instWP___redArg___lam__0), 4, 1);
lean_closure_set(v___f_39_, 0, v_inst_38_);
return v___f_39_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_ExceptT_instWPMonad___boxed(lean_object* v_m_40_, lean_object* v_ps_41_, lean_object* v_00_u03b5_42_, lean_object* v_inst_43_, lean_object* v_inst_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_Std_Do_ExceptT_instWPMonad(v_m_40_, v_ps_41_, v_00_u03b5_42_, v_inst_43_, v_inst_44_);
lean_dec_ref(v_inst_43_);
lean_dec(v_ps_41_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_OptionT_instWPMonad___redArg(lean_object* v_inst_46_){
_start:
{
lean_object* v___f_47_; 
v___f_47_ = lean_alloc_closure((void*)(l_Std_Do_OptionT_instWP___redArg___lam__0), 4, 1);
lean_closure_set(v___f_47_, 0, v_inst_46_);
return v___f_47_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_OptionT_instWPMonad(lean_object* v_m_48_, lean_object* v_ps_49_, lean_object* v_inst_50_, lean_object* v_inst_51_){
_start:
{
lean_object* v___f_52_; 
v___f_52_ = lean_alloc_closure((void*)(l_Std_Do_OptionT_instWP___redArg___lam__0), 4, 1);
lean_closure_set(v___f_52_, 0, v_inst_51_);
return v___f_52_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_OptionT_instWPMonad___boxed(lean_object* v_m_53_, lean_object* v_ps_54_, lean_object* v_inst_55_, lean_object* v_inst_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l_Std_Do_OptionT_instWPMonad(v_m_53_, v_ps_54_, v_inst_55_, v_inst_56_);
lean_dec_ref(v_inst_55_);
lean_dec(v_ps_54_);
return v_res_57_;
}
}
static lean_object* _init_l_Std_Do_EStateM_instWPMonad___redArg___closed__0(void){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Std_Do_EStateM_instWP___redArg();
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_EStateM_instWPMonad___redArg(){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = lean_obj_once(&l_Std_Do_EStateM_instWPMonad___redArg___closed__0, &l_Std_Do_EStateM_instWPMonad___redArg___closed__0_once, _init_l_Std_Do_EStateM_instWPMonad___redArg___closed__0);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_EStateM_instWPMonad___redArg___boxed(lean_object* v___dummy_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Std_Do_EStateM_instWPMonad___redArg();
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_EStateM_instWPMonad(lean_object* v_00_u03b5_63_, lean_object* v_00_u03c3_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = lean_obj_once(&l_Std_Do_EStateM_instWPMonad___redArg___closed__0, &l_Std_Do_EStateM_instWPMonad___redArg___closed__0_once, _init_l_Std_Do_EStateM_instWPMonad___redArg___closed__0);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Except_instWPMonad___redArg(){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = ((lean_object*)(l_Std_Do_Except_instWPMonad___redArg___closed__0));
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Except_instWPMonad___redArg___boxed(lean_object* v___dummy_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Std_Do_Except_instWPMonad___redArg();
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Except_instWPMonad(lean_object* v_00_u03b5_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = ((lean_object*)(l_Std_Do_Except_instWPMonad___redArg___closed__0));
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_State_instWPMonad___redArg(){
_start:
{
lean_object* v___f_77_; 
v___f_77_ = ((lean_object*)(l_Std_Do_State_instWPMonad___redArg___closed__0));
return v___f_77_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_State_instWPMonad___redArg___boxed(lean_object* v___dummy_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_Std_Do_State_instWPMonad___redArg();
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_State_instWPMonad(lean_object* v_00_u03c3_80_){
_start:
{
lean_object* v___f_81_; 
v___f_81_ = ((lean_object*)(l_Std_Do_State_instWPMonad___redArg___closed__0));
return v___f_81_;
}
}
static lean_object* _init_l_Std_Do_Reader_instWPMonad___redArg___closed__0(void){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Std_Do_Reader_instWP___redArg();
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Reader_instWPMonad___redArg(){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = lean_obj_once(&l_Std_Do_Reader_instWPMonad___redArg___closed__0, &l_Std_Do_Reader_instWPMonad___redArg___closed__0_once, _init_l_Std_Do_Reader_instWPMonad___redArg___closed__0);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Reader_instWPMonad___redArg___boxed(lean_object* v___dummy_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Std_Do_Reader_instWPMonad___redArg();
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_Reader_instWPMonad(lean_object* v_00_u03c1_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = lean_obj_once(&l_Std_Do_Reader_instWPMonad___redArg___closed__0, &l_Std_Do_Reader_instWPMonad___redArg___closed__0_once, _init_l_Std_Do_Reader_instWPMonad___redArg___closed__0);
return v___x_88_;
}
}
lean_object* runtime_initialize_Std_Do_WP_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Do_WP_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Do_WP_Monad(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Do_WP_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Do_WP_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Do_WP_Monad(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Do_WP_Basic(uint8_t builtin);
lean_object* initialize_Std_Do_WP_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Do_WP_Monad(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Do_WP_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Do_WP_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Do_WP_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Do_WP_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Do_WP_Monad(builtin);
}
#ifdef __cplusplus
}
#endif
