// Lean compiler output
// Module: Lake.Util.Error
// Imports: public import Init.System.IO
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
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_EIO_toBaseIO___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadErrorIO___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadErrorIO___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadErrorIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadErrorIO___closed__0 = (const lean_object*)&l_Lake_instMonadErrorIO___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMonadErrorIO = (const lean_object*)&l_Lake_instMonadErrorIO___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadErrorEIOString___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorEIOString___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadErrorEIOString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadErrorEIOString___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadErrorEIOString___closed__0 = (const lean_object*)&l_Lake_instMonadErrorEIOString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMonadErrorEIOString = (const lean_object*)&l_Lake_instMonadErrorEIOString___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadErrorExceptString___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorExceptString___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instMonadErrorExceptString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instMonadErrorExceptString___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instMonadErrorExceptString___closed__0 = (const lean_object*)&l_Lake_instMonadErrorExceptString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instMonadErrorExceptString = (const lean_object*)&l_Lake_instMonadErrorExceptString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_MonadError_runEIO___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadError_runEIO___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadError_runEIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadError_runIO___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadError_runIO___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MonadError_runIO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instMonadErrorOfMonadLift___redArg___lam__0(lean_object* v_inst_1_, lean_object* v_inst_2_, lean_object* v_00_u03b1_3_, lean_object* v_msg_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_apply_2(v_inst_1_, lean_box(0), v_msg_4_);
v___x_6_ = lean_apply_2(v_inst_2_, lean_box(0), v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorOfMonadLift___redArg(lean_object* v_inst_7_, lean_object* v_inst_8_){
_start:
{
lean_object* v___f_9_; 
v___f_9_ = lean_alloc_closure((void*)(l_Lake_instMonadErrorOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_9_, 0, v_inst_8_);
lean_closure_set(v___f_9_, 1, v_inst_7_);
return v___f_9_;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorOfMonadLift(lean_object* v_m_10_, lean_object* v_n_11_, lean_object* v_inst_12_, lean_object* v_inst_13_){
_start:
{
lean_object* v___f_14_; 
v___f_14_ = lean_alloc_closure((void*)(l_Lake_instMonadErrorOfMonadLift___redArg___lam__0), 4, 2);
lean_closure_set(v___f_14_, 0, v_inst_13_);
lean_closure_set(v___f_14_, 1, v_inst_12_);
return v___f_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadErrorIO___lam__0(lean_object* v_00_u03b1_15_, lean_object* v_msg_16_){
_start:
{
lean_object* v___x_18_; uint8_t v_tag_19_; 
v___x_18_ = lean_mk_io_user_error(v_msg_16_);
v_tag_19_ = 1;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorIO___lam__0___boxed(lean_object* v_00_u03b1_20_, lean_object* v_msg_21_, lean_object* v___y_22_){
_start:
{
lean_object* v_res_23_; 
{
struct lean_results_1 _res = l_Lake_instMonadErrorIO___lam__0(v_00_u03b1_20_, v_msg_21_);
v_res_23_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_23_, 0, _res.v0);
}
return v_res_23_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadErrorEIOString___lam__0(lean_object* v_00_u03b1_26_, lean_object* v_msg_27_){
_start:
{
uint8_t v_tag_29_; 
v_tag_29_ = 1;
struct lean_results_1 _res = {v_msg_27_, v_tag_29_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorEIOString___lam__0___boxed(lean_object* v_00_u03b1_30_, lean_object* v_msg_31_, lean_object* v___y_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lake_instMonadErrorEIOString___lam__0(v_00_u03b1_30_, v_msg_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_instMonadErrorExceptString___lam__0(lean_object* v_00_u03b1_36_, lean_object* v_msg_37_){
_start:
{
uint8_t v_tag_38_; 
v_tag_38_ = 0;
struct lean_results_1 _res = {v_msg_37_, v_tag_38_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_instMonadErrorExceptString___lam__0___boxed(lean_object* v_00_u03b1_39_, lean_object* v_msg_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lake_instMonadErrorExceptString___lam__0(v_00_u03b1_39_, v_msg_40_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadError_runEIO___redArg___lam__0(lean_object* v_inst_44_, lean_object* v_inst_45_, lean_object* v_toPure_46_, lean_object* v_____do__lift_47_){
_start:
{
if (lean_ptr_tag(v_____do__lift_47_) == 0)
{
lean_object* v_a_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
lean_dec(v_toPure_46_);
v_a_48_ = lean_ctor_get(v_____do__lift_47_, 0);
lean_inc(v_a_48_);
lean_dec_ref_known(v_____do__lift_47_, 1);
v___x_49_ = lean_apply_1(v_inst_44_, v_a_48_);
v___x_50_ = lean_apply_2(v_inst_45_, lean_box(0), v___x_49_);
return v___x_50_;
}
else
{
lean_object* v_a_51_; lean_object* v___x_52_; 
lean_dec(v_inst_45_);
lean_dec_ref(v_inst_44_);
v_a_51_ = lean_ctor_get(v_____do__lift_47_, 0);
lean_inc(v_a_51_);
lean_dec_ref_known(v_____do__lift_47_, 1);
v___x_52_ = lean_apply_2(v_toPure_46_, lean_box(0), v_a_51_);
return v___x_52_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MonadError_runEIO___redArg(lean_object* v_inst_53_, lean_object* v_inst_54_, lean_object* v_inst_55_, lean_object* v_inst_56_, lean_object* v_x_57_){
_start:
{
lean_object* v_toApplicative_58_; lean_object* v_toBind_59_; lean_object* v_toPure_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___f_63_; lean_object* v___x_64_; 
v_toApplicative_58_ = lean_ctor_get(v_inst_53_, 0);
lean_inc_ref(v_toApplicative_58_);
v_toBind_59_ = lean_ctor_get(v_inst_53_, 1);
lean_inc(v_toBind_59_);
lean_dec_ref(v_inst_53_);
v_toPure_60_ = lean_ctor_get(v_toApplicative_58_, 1);
lean_inc(v_toPure_60_);
lean_dec_ref(v_toApplicative_58_);
v___x_61_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_61_, 0, lean_box(0));
lean_closure_set(v___x_61_, 1, lean_box(0));
lean_closure_set(v___x_61_, 2, v_x_57_);
v___x_62_ = lean_apply_2(v_inst_55_, lean_box(0), v___x_61_);
v___f_63_ = lean_alloc_closure((void*)(l_Lake_MonadError_runEIO___redArg___lam__0), 4, 3);
lean_closure_set(v___f_63_, 0, v_inst_56_);
lean_closure_set(v___f_63_, 1, v_inst_54_);
lean_closure_set(v___f_63_, 2, v_toPure_60_);
v___x_64_ = lean_apply_4(v_toBind_59_, lean_box(0), lean_box(0), v___x_62_, v___f_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadError_runEIO(lean_object* v_m_65_, lean_object* v_00_u03b5_66_, lean_object* v_00_u03b1_67_, lean_object* v_inst_68_, lean_object* v_inst_69_, lean_object* v_inst_70_, lean_object* v_inst_71_, lean_object* v_x_72_){
_start:
{
lean_object* v_toApplicative_73_; lean_object* v_toBind_74_; lean_object* v_toPure_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___f_78_; lean_object* v___x_79_; 
v_toApplicative_73_ = lean_ctor_get(v_inst_68_, 0);
lean_inc_ref(v_toApplicative_73_);
v_toBind_74_ = lean_ctor_get(v_inst_68_, 1);
lean_inc(v_toBind_74_);
lean_dec_ref(v_inst_68_);
v_toPure_75_ = lean_ctor_get(v_toApplicative_73_, 1);
lean_inc(v_toPure_75_);
lean_dec_ref(v_toApplicative_73_);
v___x_76_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_76_, 0, lean_box(0));
lean_closure_set(v___x_76_, 1, lean_box(0));
lean_closure_set(v___x_76_, 2, v_x_72_);
v___x_77_ = lean_apply_2(v_inst_70_, lean_box(0), v___x_76_);
v___f_78_ = lean_alloc_closure((void*)(l_Lake_MonadError_runEIO___redArg___lam__0), 4, 3);
lean_closure_set(v___f_78_, 0, v_inst_71_);
lean_closure_set(v___f_78_, 1, v_inst_69_);
lean_closure_set(v___f_78_, 2, v_toPure_75_);
v___x_79_ = lean_apply_4(v_toBind_74_, lean_box(0), lean_box(0), v___x_77_, v___f_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadError_runIO___redArg___lam__0(lean_object* v_inst_80_, lean_object* v_toPure_81_, lean_object* v_____do__lift_82_){
_start:
{
if (lean_ptr_tag(v_____do__lift_82_) == 0)
{
lean_object* v_a_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
lean_dec(v_toPure_81_);
v_a_83_ = lean_ctor_get(v_____do__lift_82_, 0);
lean_inc(v_a_83_);
lean_dec_ref_known(v_____do__lift_82_, 1);
v___x_84_ = lean_io_error_to_string(v_a_83_);
v___x_85_ = lean_apply_2(v_inst_80_, lean_box(0), v___x_84_);
return v___x_85_;
}
else
{
lean_object* v_a_86_; lean_object* v___x_87_; 
lean_dec(v_inst_80_);
v_a_86_ = lean_ctor_get(v_____do__lift_82_, 0);
lean_inc(v_a_86_);
lean_dec_ref_known(v_____do__lift_82_, 1);
v___x_87_ = lean_apply_2(v_toPure_81_, lean_box(0), v_a_86_);
return v___x_87_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MonadError_runIO___redArg(lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_inst_90_, lean_object* v_x_91_){
_start:
{
lean_object* v_toApplicative_92_; lean_object* v_toBind_93_; lean_object* v_toPure_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___f_97_; lean_object* v___x_98_; 
v_toApplicative_92_ = lean_ctor_get(v_inst_88_, 0);
lean_inc_ref(v_toApplicative_92_);
v_toBind_93_ = lean_ctor_get(v_inst_88_, 1);
lean_inc(v_toBind_93_);
lean_dec_ref(v_inst_88_);
v_toPure_94_ = lean_ctor_get(v_toApplicative_92_, 1);
lean_inc(v_toPure_94_);
lean_dec_ref(v_toApplicative_92_);
v___x_95_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_95_, 0, lean_box(0));
lean_closure_set(v___x_95_, 1, lean_box(0));
lean_closure_set(v___x_95_, 2, v_x_91_);
v___x_96_ = lean_apply_2(v_inst_90_, lean_box(0), v___x_95_);
v___f_97_ = lean_alloc_closure((void*)(l_Lake_MonadError_runIO___redArg___lam__0), 3, 2);
lean_closure_set(v___f_97_, 0, v_inst_89_);
lean_closure_set(v___f_97_, 1, v_toPure_94_);
v___x_98_ = lean_apply_4(v_toBind_93_, lean_box(0), lean_box(0), v___x_96_, v___f_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lake_MonadError_runIO(lean_object* v_m_99_, lean_object* v_00_u03b1_100_, lean_object* v_inst_101_, lean_object* v_inst_102_, lean_object* v_inst_103_, lean_object* v_x_104_){
_start:
{
lean_object* v_toApplicative_105_; lean_object* v_toBind_106_; lean_object* v_toPure_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___f_110_; lean_object* v___x_111_; 
v_toApplicative_105_ = lean_ctor_get(v_inst_101_, 0);
lean_inc_ref(v_toApplicative_105_);
v_toBind_106_ = lean_ctor_get(v_inst_101_, 1);
lean_inc(v_toBind_106_);
lean_dec_ref(v_inst_101_);
v_toPure_107_ = lean_ctor_get(v_toApplicative_105_, 1);
lean_inc(v_toPure_107_);
lean_dec_ref(v_toApplicative_105_);
v___x_108_ = lean_alloc_closure((void*)(l_EIO_toBaseIO___boxed), 4, 3);
lean_closure_set(v___x_108_, 0, lean_box(0));
lean_closure_set(v___x_108_, 1, lean_box(0));
lean_closure_set(v___x_108_, 2, v_x_104_);
v___x_109_ = lean_apply_2(v_inst_103_, lean_box(0), v___x_108_);
v___f_110_ = lean_alloc_closure((void*)(l_Lake_MonadError_runIO___redArg___lam__0), 3, 2);
lean_closure_set(v___f_110_, 0, v_inst_102_);
lean_closure_set(v___f_110_, 1, v_toPure_107_);
v___x_111_ = lean_apply_4(v_toBind_106_, lean_box(0), lean_box(0), v___x_109_, v___f_110_);
return v___x_111_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Error(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Error(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Error(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Error(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Error(builtin);
}
#ifdef __cplusplus
}
#endif
