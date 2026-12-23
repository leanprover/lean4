// Lean compiler output
// Module: Init.Data.RArray
// Imports: public import Init.GetElem import Init.PropLemmas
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_leaf_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_leaf_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_branch_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_branch_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instGetElemRArrayNatTrue___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instGetElemRArrayNatTrue___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___closed__0 = (const lean_object*)&l_Lean_instGetElemRArrayNatTrue___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg();
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_size(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_size___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_RArray_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_ctorIdx___impl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_RArray_ctorIdx___impl(v_00_u03b1_8_, v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
if (lean_obj_tag(v_t_11_) == 0)
{
lean_object* v_a_13_; lean_object* v___x_14_; 
v_a_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_13_);
lean_dec_ref_known(v_t_11_, 1);
v___x_14_ = lean_apply_1(v_k_12_, v_a_13_);
return v___x_14_;
}
else
{
lean_object* v_a_15_; lean_object* v_a_16_; lean_object* v_a_17_; lean_object* v___x_18_; 
v_a_15_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_15_);
v_a_16_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_a_16_);
v_a_17_ = lean_ctor_get(v_t_11_, 2);
lean_inc_ref(v_a_17_);
lean_dec_ref_known(v_t_11_, 3);
v___x_18_ = lean_apply_3(v_k_12_, v_a_15_, v_a_16_, v_a_17_);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_ctorElim(lean_object* v_00_u03b1_19_, lean_object* v_motive_20_, lean_object* v_ctorIdx_21_, lean_object* v_t_22_, lean_object* v_h_23_, lean_object* v_k_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_RArray_ctorElim___redArg(v_t_22_, v_k_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_ctorElim___boxed(lean_object* v_00_u03b1_26_, lean_object* v_motive_27_, lean_object* v_ctorIdx_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_k_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_RArray_ctorElim(v_00_u03b1_26_, v_motive_27_, v_ctorIdx_28_, v_t_29_, v_h_30_, v_k_31_);
lean_dec(v_ctorIdx_28_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_leaf_elim___redArg(lean_object* v_t_33_, lean_object* v_leaf_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_RArray_ctorElim___redArg(v_t_33_, v_leaf_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_leaf_elim(lean_object* v_00_u03b1_36_, lean_object* v_motive_37_, lean_object* v_t_38_, lean_object* v_h_39_, lean_object* v_leaf_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_RArray_ctorElim___redArg(v_t_38_, v_leaf_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_branch_elim___redArg(lean_object* v_t_42_, lean_object* v_branch_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_RArray_ctorElim___redArg(v_t_42_, v_branch_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_branch_elim(lean_object* v_00_u03b1_45_, lean_object* v_motive_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_branch_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_RArray_ctorElim___redArg(v_t_47_, v_branch_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl___redArg(lean_object* v_a_51_, lean_object* v_n_52_){
_start:
{
if (lean_obj_tag(v_a_51_) == 0)
{
lean_object* v_a_53_; 
v_a_53_ = lean_ctor_get(v_a_51_, 0);
lean_inc(v_a_53_);
return v_a_53_;
}
else
{
lean_object* v_a_54_; lean_object* v_a_55_; lean_object* v_a_56_; uint8_t v___x_57_; 
v_a_54_ = lean_ctor_get(v_a_51_, 0);
v_a_55_ = lean_ctor_get(v_a_51_, 1);
v_a_56_ = lean_ctor_get(v_a_51_, 2);
v___x_57_ = lean_nat_dec_lt(v_n_52_, v_a_54_);
if (v___x_57_ == 0)
{
v_a_51_ = v_a_56_;
goto _start;
}
else
{
v_a_51_ = v_a_55_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl___redArg___boxed(lean_object* v_a_60_, lean_object* v_n_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_RArray_getImpl___redArg(v_a_60_, v_n_61_);
lean_dec(v_n_61_);
lean_dec_ref(v_a_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl(lean_object* v_00_u03b1_63_, lean_object* v_a_64_, lean_object* v_n_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_RArray_getImpl___redArg(v_a_64_, v_n_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_getImpl___boxed(lean_object* v_00_u03b1_67_, lean_object* v_a_68_, lean_object* v_n_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_RArray_getImpl(v_00_u03b1_67_, v_a_68_, v_n_69_);
lean_dec(v_n_69_);
lean_dec_ref(v_a_68_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___lam__0(lean_object* v_a_71_, lean_object* v_n_72_, lean_object* v_x_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_RArray_getImpl___redArg(v_a_71_, v_n_72_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___lam__0___boxed(lean_object* v_a_75_, lean_object* v_n_76_, lean_object* v_x_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l_Lean_instGetElemRArrayNatTrue___redArg___lam__0(v_a_75_, v_n_76_, v_x_77_);
lean_dec(v_n_76_);
lean_dec_ref(v_a_75_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg(){
_start:
{
lean_object* v___f_81_; 
v___f_81_ = ((lean_object*)(l_Lean_instGetElemRArrayNatTrue___redArg___closed__0));
return v___f_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue___redArg___boxed(lean_object* v___dummy_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_instGetElemRArrayNatTrue___redArg();
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_instGetElemRArrayNatTrue(lean_object* v_00_u03b1_84_){
_start:
{
lean_object* v___f_85_; 
v___f_85_ = ((lean_object*)(l_Lean_instGetElemRArrayNatTrue___redArg___closed__0));
return v___f_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_size___redArg(lean_object* v_x_86_){
_start:
{
if (lean_obj_tag(v_x_86_) == 0)
{
lean_object* v___x_87_; 
v___x_87_ = lean_unsigned_to_nat(1u);
return v___x_87_;
}
else
{
lean_object* v_a_88_; lean_object* v_a_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v_a_88_ = lean_ctor_get(v_x_86_, 1);
v_a_89_ = lean_ctor_get(v_x_86_, 2);
v___x_90_ = l_Lean_RArray_size___redArg(v_a_88_);
v___x_91_ = l_Lean_RArray_size___redArg(v_a_89_);
v___x_92_ = lean_nat_add(v___x_90_, v___x_91_);
lean_dec(v___x_91_);
lean_dec(v___x_90_);
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_size___redArg___boxed(lean_object* v_x_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_RArray_size___redArg(v_x_93_);
lean_dec_ref(v_x_93_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_size(lean_object* v_00_u03b1_95_, lean_object* v_x_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l_Lean_RArray_size___redArg(v_x_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_RArray_size___boxed(lean_object* v_00_u03b1_98_, lean_object* v_x_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_RArray_size(v_00_u03b1_98_, v_x_99_);
lean_dec_ref(v_x_99_);
return v_res_100_;
}
}
lean_object* runtime_initialize_Init_GetElem(uint8_t builtin);
lean_object* runtime_initialize_Init_PropLemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_RArray(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_RArray(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_GetElem(uint8_t builtin);
lean_object* initialize_Init_PropLemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_RArray(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_RArray(builtin);
}
#ifdef __cplusplus
}
#endif
