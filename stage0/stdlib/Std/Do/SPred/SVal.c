// Lean compiler output
// Module: Std.Do.SPred.SVal
// Imports: public import Init.Data.List.Notation import Init.SimpLemmas public import Init.Core import Init.Grind.Attr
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
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleNil;
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleCons___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleCons(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleCons___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Std_Do_SVal_instInhabitedStateTupleNil(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_box(0);
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleCons___redArg(lean_object* v_inst_2_, lean_object* v_inst_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v_inst_2_);
lean_ctor_set(v___x_4_, 1, v_inst_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleCons(lean_object* v_00_u03c3_5_, lean_object* v_00_u03c3s_6_, lean_object* v_inst_7_, lean_object* v_inst_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_9_, 0, v_inst_7_);
lean_ctor_set(v___x_9_, 1, v_inst_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabitedStateTupleCons___boxed(lean_object* v_00_u03c3_10_, lean_object* v_00_u03c3s_11_, lean_object* v_inst_12_, lean_object* v_inst_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Std_Do_SVal_instInhabitedStateTupleCons(v_00_u03c3_10_, v_00_u03c3s_11_, v_inst_12_, v_inst_13_);
lean_dec(v_00_u03c3s_11_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry___redArg___lam__0(lean_object* v___y_15_, lean_object* v_f_16_, lean_object* v_s_x27_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_18_, 0, v___y_15_);
lean_ctor_set(v___x_18_, 1, v_s_x27_17_);
v___x_19_ = lean_apply_1(v_f_16_, v___x_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry___redArg(lean_object* v_00_u03c3s_20_, lean_object* v_f_21_){
_start:
{
if (lean_obj_tag(v_00_u03c3s_20_) == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_22_ = lean_box(0);
v___x_23_ = lean_apply_1(v_f_21_, v___x_22_);
return v___x_23_;
}
else
{
lean_object* v_tail_24_; lean_object* v___f_25_; 
v_tail_24_ = lean_ctor_get(v_00_u03c3s_20_, 1);
lean_inc(v_tail_24_);
lean_dec_ref_known(v_00_u03c3s_20_, 2);
v___f_25_ = lean_alloc_closure((void*)(l_Std_Do_SVal_curry___redArg___lam__1), 3, 2);
lean_closure_set(v___f_25_, 0, v_f_21_);
lean_closure_set(v___f_25_, 1, v_tail_24_);
return v___f_25_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry___redArg___lam__1(lean_object* v_f_26_, lean_object* v_tail_27_, lean_object* v___y_28_){
_start:
{
lean_object* v___f_29_; lean_object* v___x_30_; 
v___f_29_ = lean_alloc_closure((void*)(l_Std_Do_SVal_curry___redArg___lam__0), 3, 2);
lean_closure_set(v___f_29_, 0, v___y_28_);
lean_closure_set(v___f_29_, 1, v_f_26_);
v___x_30_ = l_Std_Do_SVal_curry___redArg(v_tail_27_, v___f_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_curry(lean_object* v_00_u03b1_31_, lean_object* v_00_u03c3s_32_, lean_object* v_f_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l_Std_Do_SVal_curry___redArg(v_00_u03c3s_32_, v_f_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry___redArg(lean_object* v_00_u03c3s_35_, lean_object* v_f_36_, lean_object* v_a_37_){
_start:
{
if (lean_obj_tag(v_00_u03c3s_35_) == 0)
{
lean_dec(v_a_37_);
return v_f_36_;
}
else
{
lean_object* v_tail_38_; lean_object* v_fst_39_; lean_object* v_snd_40_; lean_object* v___x_41_; 
v_tail_38_ = lean_ctor_get(v_00_u03c3s_35_, 1);
v_fst_39_ = lean_ctor_get(v_a_37_, 0);
lean_inc(v_fst_39_);
v_snd_40_ = lean_ctor_get(v_a_37_, 1);
lean_inc(v_snd_40_);
lean_dec(v_a_37_);
v___x_41_ = lean_apply_1(v_f_36_, v_fst_39_);
v_00_u03c3s_35_ = v_tail_38_;
v_f_36_ = v___x_41_;
v_a_37_ = v_snd_40_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry___redArg___boxed(lean_object* v_00_u03c3s_43_, lean_object* v_f_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Std_Do_SVal_uncurry___redArg(v_00_u03c3s_43_, v_f_44_, v_a_45_);
lean_dec(v_00_u03c3s_43_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry(lean_object* v_00_u03b1_47_, lean_object* v_00_u03c3s_48_, lean_object* v_f_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Std_Do_SVal_uncurry___redArg(v_00_u03c3s_48_, v_f_49_, v_a_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_uncurry___boxed(lean_object* v_00_u03b1_52_, lean_object* v_00_u03c3s_53_, lean_object* v_f_54_, lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Std_Do_SVal_uncurry(v_00_u03b1_52_, v_00_u03c3s_53_, v_f_54_, v_a_55_);
lean_dec(v_00_u03c3s_53_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited___redArg___lam__0(lean_object* v_inst_57_, lean_object* v_x_58_){
_start:
{
lean_inc(v_inst_57_);
return v_inst_57_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited___redArg___lam__0___boxed(lean_object* v_inst_59_, lean_object* v_x_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l_Std_Do_SVal_instInhabited___redArg___lam__0(v_inst_59_, v_x_60_);
lean_dec(v_x_60_);
lean_dec(v_inst_59_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited___redArg(lean_object* v_00_u03c3s_62_, lean_object* v_inst_63_){
_start:
{
lean_object* v___f_64_; lean_object* v___x_65_; 
v___f_64_ = lean_alloc_closure((void*)(l_Std_Do_SVal_instInhabited___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_64_, 0, v_inst_63_);
v___x_65_ = l_Std_Do_SVal_curry___redArg(v_00_u03c3s_62_, v___f_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instInhabited(lean_object* v_00_u03b1_66_, lean_object* v_00_u03c3s_67_, lean_object* v_inst_68_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Std_Do_SVal_instInhabited___redArg(v_00_u03c3s_67_, v_inst_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg___lam__0(lean_object* v_s_70_, lean_object* v_x_71_){
_start:
{
lean_inc(v_s_70_);
return v_s_70_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg___lam__0___boxed(lean_object* v_s_72_, lean_object* v_x_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Std_Do_SVal_instGetTyCons___redArg___lam__0(v_s_72_, v_x_73_);
lean_dec(v_x_73_);
lean_dec(v_s_72_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg___lam__1(lean_object* v_00_u03c3s_75_, lean_object* v_s_76_){
_start:
{
lean_object* v___f_77_; lean_object* v___x_78_; 
v___f_77_ = lean_alloc_closure((void*)(l_Std_Do_SVal_instGetTyCons___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_77_, 0, v_s_76_);
v___x_78_ = l_Std_Do_SVal_curry___redArg(v_00_u03c3s_75_, v___f_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons___redArg(lean_object* v_00_u03c3s_79_){
_start:
{
lean_object* v___f_80_; 
v___f_80_ = lean_alloc_closure((void*)(l_Std_Do_SVal_instGetTyCons___redArg___lam__1), 2, 1);
lean_closure_set(v___f_80_, 0, v_00_u03c3s_79_);
return v___f_80_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons(lean_object* v_00_u03c3_81_, lean_object* v_00_u03c3s_82_){
_start:
{
lean_object* v___f_83_; 
v___f_83_ = lean_alloc_closure((void*)(l_Std_Do_SVal_instGetTyCons___redArg___lam__1), 2, 1);
lean_closure_set(v___f_83_, 0, v_00_u03c3s_82_);
return v___f_83_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons__1___redArg(lean_object* v_inst_84_){
_start:
{
lean_object* v___f_85_; 
v___f_85_ = lean_alloc_closure((void*)(l_Std_Do_SVal_instInhabited___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_85_, 0, v_inst_84_);
return v___f_85_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons__1(lean_object* v_00_u03c3_u2081_86_, lean_object* v_00_u03c3s_87_, lean_object* v_00_u03c3_u2082_88_, lean_object* v_inst_89_){
_start:
{
lean_object* v___f_90_; 
v___f_90_ = lean_alloc_closure((void*)(l_Std_Do_SVal_instInhabited___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_90_, 0, v_inst_89_);
return v___f_90_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_instGetTyCons__1___boxed(lean_object* v_00_u03c3_u2081_91_, lean_object* v_00_u03c3s_92_, lean_object* v_00_u03c3_u2082_93_, lean_object* v_inst_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l_Std_Do_SVal_instGetTyCons__1(v_00_u03c3_u2081_91_, v_00_u03c3s_92_, v_00_u03c3_u2082_93_, v_inst_94_);
lean_dec(v_00_u03c3s_92_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe___redArg(lean_object* v_inst_96_){
_start:
{
lean_inc(v_inst_96_);
return v_inst_96_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe___redArg___boxed(lean_object* v_inst_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Std_Do_SVal_getThe___redArg(v_inst_97_);
lean_dec(v_inst_97_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe(lean_object* v_00_u03c3s_99_, lean_object* v_00_u03c3_100_, lean_object* v_inst_101_){
_start:
{
lean_inc(v_inst_101_);
return v_inst_101_;
}
}
LEAN_EXPORT lean_object* l_Std_Do_SVal_getThe___boxed(lean_object* v_00_u03c3s_102_, lean_object* v_00_u03c3_103_, lean_object* v_inst_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_Std_Do_SVal_getThe(v_00_u03c3s_102_, v_00_u03c3_103_, v_inst_104_);
lean_dec(v_inst_104_);
lean_dec(v_00_u03c3s_102_);
return v_res_105_;
}
}
lean_object* runtime_initialize_Init_Data_List_Notation(uint8_t builtin);
lean_object* runtime_initialize_Init_SimpLemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Core(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Attr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Do_SPred_SVal(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_SimpLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Do_SVal_instInhabitedStateTupleNil = _init_l_Std_Do_SVal_instInhabitedStateTupleNil();
lean_mark_persistent(l_Std_Do_SVal_instInhabitedStateTupleNil);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Do_SPred_SVal(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_Notation(uint8_t builtin);
lean_object* initialize_Init_SimpLemmas(uint8_t builtin);
lean_object* initialize_Init_Core(uint8_t builtin);
lean_object* initialize_Init_Grind_Attr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Do_SPred_SVal(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_SimpLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Do_SPred_SVal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Do_SPred_SVal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Do_SPred_SVal(builtin);
}
#ifdef __cplusplus
}
#endif
