// Lean compiler output
// Module: Init.Data.String.Hashable
// Imports: public import Init.Data.Hashable public import Init.Data.String.Defs public import Init.Data.String.Subslice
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
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
LEAN_EXPORT uint64_t l_String_instHashableRaw_hash(lean_object*);
LEAN_EXPORT lean_object* l_String_instHashableRaw_hash___boxed(lean_object*);
static const lean_closure_object l_String_instHashableRaw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_instHashableRaw_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_instHashableRaw___closed__0 = (const lean_object*)&l_String_instHashableRaw___closed__0_value;
LEAN_EXPORT const lean_object* l_String_instHashableRaw = (const lean_object*)&l_String_instHashableRaw___closed__0_value;
LEAN_EXPORT uint64_t l_String_instHashablePos_hash___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_instHashablePos_hash___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_String_instHashablePos_hash(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHashablePos_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHashablePos(lean_object*);
LEAN_EXPORT uint64_t l_String_instHashablePos__1_hash___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_instHashablePos__1_hash___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_String_instHashablePos__1_hash(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHashablePos__1_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHashablePos__1(lean_object*);
LEAN_EXPORT uint64_t l_String_instHashableSubslice_hash___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_instHashableSubslice_hash___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_String_instHashableSubslice_hash(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHashableSubslice_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHashableSubslice(lean_object*);
LEAN_EXPORT uint64_t l_String_instHashableRaw_hash(lean_object* v_t_1_){
_start:
{
uint64_t v___x_2_; 
v___x_2_ = lean_uint64_of_nat(v_t_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_String_instHashableRaw_hash___boxed(lean_object* v_t_3_){
_start:
{
uint64_t v_res_4_; lean_object* v_r_5_; 
v_res_4_ = l_String_instHashableRaw_hash(v_t_3_);
lean_dec(v_t_3_);
v_r_5_ = lean_box_uint64(v_res_4_);
return v_r_5_;
}
}
LEAN_EXPORT uint64_t l_String_instHashablePos_hash___redArg(lean_object* v_t_8_){
_start:
{
uint64_t v___x_9_; 
v___x_9_ = lean_uint64_of_nat(v_t_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_String_instHashablePos_hash___redArg___boxed(lean_object* v_t_10_){
_start:
{
uint64_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_String_instHashablePos_hash___redArg(v_t_10_);
lean_dec(v_t_10_);
v_r_12_ = lean_box_uint64(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint64_t l_String_instHashablePos_hash(lean_object* v_s_13_, lean_object* v_t_14_){
_start:
{
uint64_t v___x_15_; 
v___x_15_ = lean_uint64_of_nat(v_t_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_String_instHashablePos_hash___boxed(lean_object* v_s_16_, lean_object* v_t_17_){
_start:
{
uint64_t v_res_18_; lean_object* v_r_19_; 
v_res_18_ = l_String_instHashablePos_hash(v_s_16_, v_t_17_);
lean_dec(v_t_17_);
lean_dec_ref(v_s_16_);
v_r_19_ = lean_box_uint64(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT lean_object* l_String_instHashablePos(lean_object* v_s_20_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_alloc_closure((void*)(l_String_instHashablePos_hash___boxed), 2, 1);
lean_closure_set(v___x_21_, 0, v_s_20_);
return v___x_21_;
}
}
LEAN_EXPORT uint64_t l_String_instHashablePos__1_hash___redArg(lean_object* v_t_22_){
_start:
{
uint64_t v___x_23_; 
v___x_23_ = lean_uint64_of_nat(v_t_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_String_instHashablePos__1_hash___redArg___boxed(lean_object* v_t_24_){
_start:
{
uint64_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l_String_instHashablePos__1_hash___redArg(v_t_24_);
lean_dec(v_t_24_);
v_r_26_ = lean_box_uint64(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT uint64_t l_String_instHashablePos__1_hash(lean_object* v_s_27_, lean_object* v_t_28_){
_start:
{
uint64_t v___x_29_; 
v___x_29_ = lean_uint64_of_nat(v_t_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_String_instHashablePos__1_hash___boxed(lean_object* v_s_30_, lean_object* v_t_31_){
_start:
{
uint64_t v_res_32_; lean_object* v_r_33_; 
v_res_32_ = l_String_instHashablePos__1_hash(v_s_30_, v_t_31_);
lean_dec(v_t_31_);
lean_dec_ref(v_s_30_);
v_r_33_ = lean_box_uint64(v_res_32_);
return v_r_33_;
}
}
LEAN_EXPORT lean_object* l_String_instHashablePos__1(lean_object* v_s_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = lean_alloc_closure((void*)(l_String_instHashablePos__1_hash___boxed), 2, 1);
lean_closure_set(v___x_35_, 0, v_s_34_);
return v___x_35_;
}
}
LEAN_EXPORT uint64_t l_String_instHashableSubslice_hash___redArg(lean_object* v_t_36_){
_start:
{
lean_object* v_startInclusive_37_; lean_object* v_endExclusive_38_; uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; 
v_startInclusive_37_ = lean_ctor_get(v_t_36_, 0);
v_endExclusive_38_ = lean_ctor_get(v_t_36_, 1);
v___x_39_ = lean_uint64_of_nat(v_startInclusive_37_);
v___x_40_ = lean_uint64_of_nat(v_endExclusive_38_);
v___x_41_ = lean_uint64_mix_hash(v___x_39_, v___x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_String_instHashableSubslice_hash___redArg___boxed(lean_object* v_t_42_){
_start:
{
uint64_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = l_String_instHashableSubslice_hash___redArg(v_t_42_);
lean_dec_ref(v_t_42_);
v_r_44_ = lean_box_uint64(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT uint64_t l_String_instHashableSubslice_hash(lean_object* v_s_45_, lean_object* v_t_46_){
_start:
{
uint64_t v___x_47_; 
v___x_47_ = l_String_instHashableSubslice_hash___redArg(v_t_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_String_instHashableSubslice_hash___boxed(lean_object* v_s_48_, lean_object* v_t_49_){
_start:
{
uint64_t v_res_50_; lean_object* v_r_51_; 
v_res_50_ = l_String_instHashableSubslice_hash(v_s_48_, v_t_49_);
lean_dec_ref(v_t_49_);
lean_dec_ref(v_s_48_);
v_r_51_ = lean_box_uint64(v_res_50_);
return v_r_51_;
}
}
LEAN_EXPORT lean_object* l_String_instHashableSubslice(lean_object* v_s_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = lean_alloc_closure((void*)(l_String_instHashableSubslice_hash___boxed), 2, 1);
lean_closure_set(v___x_53_, 0, v_s_52_);
return v___x_53_;
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Subslice(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Hashable(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Hashable(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_String_Subslice(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Hashable(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Hashable(builtin);
}
#ifdef __cplusplus
}
#endif
