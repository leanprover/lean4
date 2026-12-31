// Lean compiler output
// Module: Lake.Util.Reservoir
// Imports: public import Lake.Util.JsonObject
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
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object*);
lean_object* l_Lake_JsonObject_getJson_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Option_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lake_JsonObject_fromJson_x3f___boxed(lean_object*);
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
static const lean_string_object l_Lake_Reservoir_lakeHeaders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "X-Reservoir-Api-Version:1.0.0"};
static const lean_object* l_Lake_Reservoir_lakeHeaders___closed__0 = (const lean_object*)&l_Lake_Reservoir_lakeHeaders___closed__0_value;
static const lean_string_object l_Lake_Reservoir_lakeHeaders___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "X-Lake-Registry-Api-Version:0.1.0"};
static const lean_object* l_Lake_Reservoir_lakeHeaders___closed__1 = (const lean_object*)&l_Lake_Reservoir_lakeHeaders___closed__1_value;
static const lean_array_object l_Lake_Reservoir_lakeHeaders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lake_Reservoir_lakeHeaders___closed__0_value),((lean_object*)&l_Lake_Reservoir_lakeHeaders___closed__1_value)}};
static const lean_object* l_Lake_Reservoir_lakeHeaders___closed__2 = (const lean_object*)&l_Lake_Reservoir_lakeHeaders___closed__2_value;
LEAN_EXPORT const lean_object* l_Lake_Reservoir_lakeHeaders = (const lean_object*)&l_Lake_Reservoir_lakeHeaders___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_data_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_data_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_error_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_error_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__0 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__0_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__1 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__1_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "data: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__2 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__2_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__3 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__3_value;
static const lean_closure_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_JsonObject_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__4 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__4_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "error: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__5 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__5_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "status"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__6 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__6_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "property not found: status"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__7 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__7_value;
static const lean_ctor_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__7_value)}};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__8 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__8_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "status: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__9 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__9_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__10 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__10_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "property not found: message"};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__11 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__11_value;
static const lean_ctor_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__11_value)}};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__12 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__12_value;
static const lean_string_object l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "message: "};
static const lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__13 = (const lean_object*)&l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instFromJsonReservoirResp___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instFromJsonReservoirResp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl___redArg(lean_object* v_x_10_){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_tag_nat(v_x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl___redArg___boxed(lean_object* v_x_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_Lake_ReservoirResp_ctorIdx___impl___redArg(v_x_12_);
lean_dec_ref(v_x_12_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl(lean_object* v_00_u03b1_14_, lean_object* v_x_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_tag_nat(v_x_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorIdx___impl___boxed(lean_object* v_00_u03b1_17_, lean_object* v_x_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = l_Lake_ReservoirResp_ctorIdx___impl(v_00_u03b1_17_, v_x_18_);
lean_dec_ref(v_x_18_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorElim___redArg(lean_object* v_t_20_, lean_object* v_k_21_){
_start:
{
if (lean_ptr_tag(v_t_20_) == 0)
{
lean_object* v_a_22_; lean_object* v___x_23_; 
v_a_22_ = lean_ctor_get(v_t_20_, 0);
lean_inc(v_a_22_);
lean_dec_ref_known(v_t_20_, 1);
v___x_23_ = lean_apply_1(v_k_21_, v_a_22_);
return v___x_23_;
}
else
{
lean_object* v_status_24_; lean_object* v_message_25_; lean_object* v___x_26_; 
v_status_24_ = lean_ctor_get(v_t_20_, 0);
lean_inc(v_status_24_);
v_message_25_ = lean_ctor_get(v_t_20_, 1);
lean_inc_ref(v_message_25_);
lean_dec_ref_known(v_t_20_, 2);
v___x_26_ = lean_apply_2(v_k_21_, v_status_24_, v_message_25_);
return v___x_26_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorElim(lean_object* v_00_u03b1_27_, lean_object* v_motive_28_, lean_object* v_ctorIdx_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_k_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lake_ReservoirResp_ctorElim___redArg(v_t_30_, v_k_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_ctorElim___boxed(lean_object* v_00_u03b1_34_, lean_object* v_motive_35_, lean_object* v_ctorIdx_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_k_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lake_ReservoirResp_ctorElim(v_00_u03b1_34_, v_motive_35_, v_ctorIdx_36_, v_t_37_, v_h_38_, v_k_39_);
lean_dec(v_ctorIdx_36_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_data_elim___redArg(lean_object* v_t_41_, lean_object* v_data_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lake_ReservoirResp_ctorElim___redArg(v_t_41_, v_data_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_data_elim(lean_object* v_00_u03b1_44_, lean_object* v_motive_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_data_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lake_ReservoirResp_ctorElim___redArg(v_t_46_, v_data_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_error_elim___redArg(lean_object* v_t_50_, lean_object* v_error_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lake_ReservoirResp_ctorElim___redArg(v_t_50_, v_error_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_error_elim(lean_object* v_00_u03b1_53_, lean_object* v_motive_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_error_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lake_ReservoirResp_ctorElim___redArg(v_t_55_, v_error_57_);
return v___x_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f___redArg(lean_object* v_inst_75_, lean_object* v_val_76_){
_start:
{
lean_object* v___y_90_; uint8_t v___y_91_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_76_);
v___y_90_ = _res.v0;
v___y_91_ = _res.v1;
}
if (v___y_91_ == 1)
{
lean_object* v___f_92_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___f_92_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__0));
v___x_115_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__3));
v___x_116_ = l_Lake_JsonObject_getJson_x3f(v___y_90_, v___x_115_);
if (!lean_is_scalar(v___x_116_))
{
lean_object* v_val_117_; lean_object* v___x_118_; lean_object* v___y_119_; uint8_t v___y_120_; 
v_val_117_ = lean_ctor_get(v___x_116_, 0);
lean_inc(v_val_117_);
lean_dec_ref_known(v___x_116_, 1);
v___x_118_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__4));
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___redArg(v___x_118_, v_val_117_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v_tag_123_; 
lean_dec(v___y_90_);
lean_dec(v_val_76_);
lean_dec_ref(v_inst_75_);
v___x_121_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__5));
v___x_122_ = lean_string_append(v___x_121_, v___y_119_);
lean_dec(v___y_119_);
v_tag_123_ = 0;
struct lean_results_1 _res = {v___x_122_, v_tag_123_};
return _res;
}
else
{
if (lean_obj_tag(v___y_119_) == 1)
{
lean_object* v_val_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
lean_dec(v___y_90_);
lean_dec(v_val_76_);
lean_dec_ref(v_inst_75_);
v_val_124_ = lean_ctor_get(v___y_119_, 0);
lean_inc(v_val_124_);
lean_dec_ref_known(v___y_119_, 1);
v___x_125_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__6));
v___x_126_ = l_Lake_JsonObject_getJson_x3f(v_val_124_, v___x_125_);
if (!lean_is_scalar(v___x_126_))
{
lean_object* v_val_128_; lean_object* v___y_129_; uint8_t v___y_130_; 
v_val_128_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_val_128_);
lean_dec_ref_known(v___x_126_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_val_128_);
v___y_129_ = _res.v0;
v___y_130_ = _res.v1;
}
lean_dec(v_val_128_);
if (v___y_130_ == 0)
{
lean_object* v___x_131_; lean_object* v___x_132_; uint8_t v_tag_133_; 
lean_dec(v_val_124_);
v___x_131_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__9));
v___x_132_ = lean_string_append(v___x_131_, v___y_129_);
lean_dec(v___y_129_);
v_tag_133_ = 0;
struct lean_results_1 _res = {v___x_132_, v_tag_133_};
return _res;
}
else
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__10));
v___x_135_ = l_Lake_JsonObject_getJson_x3f(v_val_124_, v___x_134_);
lean_dec(v_val_124_);
if (!lean_is_scalar(v___x_135_))
{
lean_object* v_val_137_; lean_object* v___y_138_; uint8_t v___y_139_; 
v_val_137_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_val_137_);
lean_dec_ref_known(v___x_135_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_137_);
v___y_138_ = _res.v0;
v___y_139_ = _res.v1;
}
lean_dec(v_val_137_);
if (v___y_139_ == 0)
{
lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v_tag_142_; 
lean_dec(v___y_129_);
v___x_140_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__13));
v___x_141_ = lean_string_append(v___x_140_, v___y_138_);
lean_dec(v___y_138_);
v_tag_142_ = 0;
struct lean_results_1 _res = {v___x_141_, v_tag_142_};
return _res;
}
else
{
lean_object* v___x_143_; uint8_t v_tag_144_; 
v___x_143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_143_, 0, v___y_129_);
lean_ctor_set(v___x_143_, 1, v___y_138_);
v_tag_144_ = 1;
struct lean_results_1 _res = {v___x_143_, v_tag_144_};
return _res;
}
}
else
{
lean_object* v___x_136_; 
lean_dec(v___y_129_);
v___x_136_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__12));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_136_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_136_);
lean_dec_ref(v___x_136_);
return _res;
}
}
}
else
{
lean_object* v___x_127_; 
lean_dec(v_val_124_);
v___x_127_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__8));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_127_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_127_);
lean_dec_ref(v___x_127_);
return _res;
}
}
else
{
lean_dec(v___y_119_);
goto v___jp_93_;
}
}
}
else
{
goto v___jp_93_;
}
v___jp_93_:
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__1));
v___x_95_ = l_Lake_JsonObject_getJson_x3f(v___y_90_, v___x_94_);
lean_dec(v___y_90_);
if (!lean_is_scalar(v___x_95_))
{
lean_object* v_val_96_; lean_object* v___y_97_; uint8_t v___y_98_; 
v_val_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_val_96_);
lean_dec_ref_known(v___x_95_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___redArg(v___f_92_, v_val_96_);
v___y_97_ = _res.v0;
v___y_98_ = _res.v1;
}
if (v___y_98_ == 0)
{
lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v_tag_101_; 
lean_dec(v_val_76_);
lean_dec_ref(v_inst_75_);
v___x_99_ = ((lean_object*)(l_Lake_ReservoirResp_fromJson_x3f___redArg___closed__2));
v___x_100_ = lean_string_append(v___x_99_, v___y_97_);
lean_dec(v___y_97_);
v_tag_101_ = 0;
struct lean_results_1 _res = {v___x_100_, v_tag_101_};
return _res;
}
else
{
if (lean_obj_tag(v___y_97_) == 1)
{
lean_object* v_val_102_; lean_object* v___x_103_; 
lean_dec(v_val_76_);
v_val_102_ = lean_ctor_get(v___y_97_, 0);
lean_inc(v_val_102_);
lean_dec_ref_known(v___y_97_, 1);
v___x_103_ = lean_apply_1(v_inst_75_, v_val_102_);
if (lean_ptr_tag(v___x_103_) == 0)
{
lean_object* v_a_104_; uint8_t v_tag_105_; 
v_a_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc(v_a_104_);
lean_dec_ref_known(v___x_103_, 1);
v_tag_105_ = 0;
struct lean_results_1 _res = {v_a_104_, v_tag_105_};
return _res;
}
else
{
lean_object* v_a_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_114_; 
v_a_106_ = lean_ctor_get(v___x_103_, 0);
v_isSharedCheck_114_ = !lean_is_exclusive(v___x_103_);
if (v_isSharedCheck_114_ == 0)
{
v___x_108_ = v___x_103_;
v_isShared_109_ = v_isSharedCheck_114_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_a_106_);
lean_dec(v___x_103_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_114_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_111_; 
if (v_isShared_109_ == 0)
{
lean_ctor_set_tag(v___x_108_, 0);
v___x_111_ = v___x_108_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v_a_106_);
v___x_111_ = v_reuseFailAlloc_113_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
uint8_t v_tag_112_; 
v_tag_112_ = 1;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_97_);
goto v___jp_77_;
}
}
}
else
{
goto v___jp_77_;
}
}
}
else
{
lean_object* v___x_145_; 
lean_dec(v___y_90_);
v___x_145_ = lean_apply_1(v_inst_75_, v_val_76_);
if (lean_ptr_tag(v___x_145_) == 0)
{
lean_object* v_a_146_; uint8_t v_tag_147_; 
v_a_146_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_a_146_);
lean_dec_ref_known(v___x_145_, 1);
v_tag_147_ = 0;
struct lean_results_1 _res = {v_a_146_, v_tag_147_};
return _res;
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_156_; 
v_a_148_ = lean_ctor_get(v___x_145_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_145_);
if (v_isSharedCheck_156_ == 0)
{
v___x_150_ = v___x_145_;
v_isShared_151_ = v_isSharedCheck_156_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v___x_145_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_156_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set_tag(v___x_150_, 0);
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_a_148_);
v___x_153_ = v_reuseFailAlloc_155_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
uint8_t v_tag_154_; 
v_tag_154_ = 1;
struct lean_results_1 _res = {v___x_153_, v_tag_154_};
return _res;
}
}
}
}
v___jp_77_:
{
lean_object* v___x_78_; 
v___x_78_ = lean_apply_1(v_inst_75_, v_val_76_);
if (lean_ptr_tag(v___x_78_) == 0)
{
lean_object* v_a_79_; uint8_t v_tag_80_; 
v_a_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v___x_78_, 1);
v_tag_80_ = 0;
struct lean_results_1 _res = {v_a_79_, v_tag_80_};
return _res;
}
else
{
lean_object* v_a_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_89_; 
v_a_81_ = lean_ctor_get(v___x_78_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v___x_78_);
if (v_isSharedCheck_89_ == 0)
{
v___x_83_ = v___x_78_;
v_isShared_84_ = v_isSharedCheck_89_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_a_81_);
lean_dec(v___x_78_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_89_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_86_; 
if (v_isShared_84_ == 0)
{
lean_ctor_set_tag(v___x_83_, 0);
v___x_86_ = v___x_83_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_a_81_);
v___x_86_ = v_reuseFailAlloc_88_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
uint8_t v_tag_87_; 
v_tag_87_ = 1;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___redArg___boxed(lean_object* v_inst_157_, lean_object* v_val_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_Lake_ReservoirResp_fromJson_x3f___redArg(v_inst_157_, v_val_158_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ReservoirResp_fromJson_x3f(lean_object* v_00_u03b1_160_, lean_object* v_inst_161_, lean_object* v_val_162_){
_start:
{
return l_Lake_ReservoirResp_fromJson_x3f___redArg(v_inst_161_, v_val_162_);
}
}
LEAN_EXPORT lean_object* l_Lake_ReservoirResp_fromJson_x3f___boxed(lean_object* v_00_u03b1_165_, lean_object* v_inst_166_, lean_object* v_val_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l_Lake_ReservoirResp_fromJson_x3f(v_00_u03b1_165_, v_inst_166_, v_val_167_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lake_instFromJsonReservoirResp___redArg(lean_object* v_inst_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_alloc_closure((void*)(l_Lake_ReservoirResp_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_170_, 0, lean_box(0));
lean_closure_set(v___x_170_, 1, v_inst_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lake_instFromJsonReservoirResp(lean_object* v_00_u03b1_171_, lean_object* v_inst_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = lean_alloc_closure((void*)(l_Lake_ReservoirResp_fromJson_x3f___boxed), 3, 2);
lean_closure_set(v___x_173_, 0, lean_box(0));
lean_closure_set(v___x_173_, 1, v_inst_172_);
return v___x_173_;
}
}
lean_object* runtime_initialize_Lake_Util_JsonObject(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Reservoir(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Reservoir(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Util_JsonObject(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Reservoir(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Reservoir(builtin);
}
#ifdef __cplusplus
}
#endif
