// Lean compiler output
// Module: Lean.Meta.PPBinder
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_bracket(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__0 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__0_value;
static lean_once_cell_t l_Lean_LocalDecl_ppAsBinder___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalDecl_ppAsBinder___closed__1;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__2 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__2_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__3 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__3_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__4 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__4_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__5 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__5_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⦃"};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__6 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__6_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⦄"};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__7 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__7_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__8 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__8_value;
static const lean_string_object l_Lean_LocalDecl_ppAsBinder___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_LocalDecl_ppAsBinder___closed__9 = (const lean_object*)&l_Lean_LocalDecl_ppAsBinder___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ppAsBinder(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_FVarId_ppAsBinder___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarId_ppAsBinder___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_FVarId_ppAsBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FVarId_ppAsBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_LocalDecl_ppAsBinder___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__0));
v___x_3_ = l_Lean_stringToMessageData(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ppAsBinder(lean_object* v_x_12_){
_start:
{
if (lean_ptr_tag(v_x_12_) == 0)
{
lean_object* v_fvarId_13_; lean_object* v_type_14_; uint8_t v_bi_15_; lean_object* v_fst_17_; lean_object* v_snd_18_; 
v_fvarId_13_ = lean_ctor_get(v_x_12_, 1);
lean_inc(v_fvarId_13_);
v_type_14_ = lean_ctor_get(v_x_12_, 3);
lean_inc_ref(v_type_14_);
v_bi_15_ = lean_ctor_get_uint8(v_x_12_, sizeof(void*)*4);
lean_dec_ref_known(v_x_12_, 4);
switch(v_bi_15_)
{
case 0:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__2));
v___x_28_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__3));
v_fst_17_ = v___x_27_;
v_snd_18_ = v___x_28_;
goto v___jp_16_;
}
case 1:
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__4));
v___x_30_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__5));
v_fst_17_ = v___x_29_;
v_snd_18_ = v___x_30_;
goto v___jp_16_;
}
case 2:
{
lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_31_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__6));
v___x_32_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__7));
v_fst_17_ = v___x_31_;
v_snd_18_ = v___x_32_;
goto v___jp_16_;
}
case 3:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__8));
v___x_34_ = ((lean_object*)(l_Lean_LocalDecl_ppAsBinder___closed__9));
v_fst_17_ = v___x_33_;
v_snd_18_ = v___x_34_;
goto v___jp_16_;
}
default: LEAN_UNREACHABLE();
}
v___jp_16_:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_19_ = l_Lean_mkFVar(v_fvarId_13_);
v___x_20_ = l_Lean_MessageData_ofExpr(v___x_19_);
v___x_21_ = lean_obj_once(&l_Lean_LocalDecl_ppAsBinder___closed__1, &l_Lean_LocalDecl_ppAsBinder___closed__1_once, _init_l_Lean_LocalDecl_ppAsBinder___closed__1);
v___x_22_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_22_, 0, v___x_20_);
lean_ctor_set(v___x_22_, 1, v___x_21_);
v___x_23_ = l_Lean_MessageData_ofExpr(v_type_14_);
v___x_24_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_24_, 0, v___x_22_);
lean_ctor_set(v___x_24_, 1, v___x_23_);
lean_inc_ref(v_snd_18_);
lean_inc_ref(v_fst_17_);
v___x_25_ = l_Lean_MessageData_bracket(v_fst_17_, v___x_24_, v_snd_18_);
v___x_26_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
return v___x_26_;
}
}
else
{
lean_object* v___x_35_; 
lean_dec_ref_known(v_x_12_, 5);
v___x_35_ = lean_box(0);
return v___x_35_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_FVarId_ppAsBinder___redArg(lean_object* v_fvarId_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v___y_41_; uint8_t v___y_42_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_36_, v_a_37_, v_a_38_, v_a_39_);
v___y_41_ = _res.v0;
v___y_42_ = _res.v1;
}
if (v___y_42_ == 0)
{
lean_object* v___x_43_; uint8_t v_tag_44_; 
v___x_43_ = l_Lean_LocalDecl_ppAsBinder(v___y_41_);
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
else
{
uint8_t v_tag_45_; 
v_tag_45_ = 1;
struct lean_results_1 _res = {v___y_41_, v_tag_45_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FVarId_ppAsBinder___redArg___boxed(lean_object* v_fvarId_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l_Lean_FVarId_ppAsBinder___redArg(v_fvarId_46_, v_a_47_, v_a_48_, v_a_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v_a_49_);
lean_dec_ref(v_a_48_);
lean_dec_ref(v_a_47_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_FVarId_ppAsBinder(lean_object* v_fvarId_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v___y_58_; uint8_t v___y_59_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_52_, v_a_53_, v_a_55_, v_a_56_);
v___y_58_ = _res.v0;
v___y_59_ = _res.v1;
}
if (v___y_59_ == 0)
{
lean_object* v___x_60_; uint8_t v_tag_61_; 
v___x_60_ = l_Lean_LocalDecl_ppAsBinder(v___y_58_);
v_tag_61_ = 0;
struct lean_results_1 _res = {v___x_60_, v_tag_61_};
return _res;
}
else
{
uint8_t v_tag_62_; 
v_tag_62_ = 1;
struct lean_results_1 _res = {v___y_58_, v_tag_62_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FVarId_ppAsBinder___boxed(lean_object* v_fvarId_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l_Lean_FVarId_ppAsBinder(v_fvarId_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
return v_res_69_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_PPBinder(uint8_t builtin) {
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
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_PPBinder(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_PPBinder(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PPBinder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_PPBinder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_PPBinder(builtin);
}
#ifdef __cplusplus
}
#endif
