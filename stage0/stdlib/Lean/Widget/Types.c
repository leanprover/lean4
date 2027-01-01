// Lean compiler output
// Module: Lean.Widget.Types
// Imports: public import Lean.Server.Rpc.Basic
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
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_UInt64_fromJson_x3f(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_bignumToJson(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "javascriptHash"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "props"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_17__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_17__value;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34__spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_40__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_40_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_40__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_40_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_40__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_enc_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg___lam__0_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1____boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodableWidgetInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableWidgetInstance_enc_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance___closed__0 = (const lean_object*)&l_Lean_Widget_instRpcEncodableWidgetInstance___closed__0_value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableWidgetInstance___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance___closed__1 = (const lean_object*)&l_Lean_Widget_instRpcEncodableWidgetInstance___closed__1_value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableWidgetInstance___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableWidgetInstance___closed__0_value),((lean_object*)&l_Lean_Widget_instRpcEncodableWidgetInstance___closed__1_value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance___closed__2 = (const lean_object*)&l_Lean_Widget_instRpcEncodableWidgetInstance___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance = (const lean_object*)&l_Lean_Widget_instRpcEncodableWidgetInstance___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0(lean_object* v_j_1_, lean_object* v_k_2_){
_start:
{
lean_object* v___x_3_; uint8_t v_tag_4_; 
v___x_3_ = l_Lean_Json_getObjValD(v_j_1_, v_k_2_);
v_tag_4_ = 1;
struct lean_results_1 _res = {v___x_3_, v_tag_4_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0___boxed(lean_object* v_j_5_, lean_object* v_k_6_){
_start:
{
lean_object* v_res_7_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0(v_j_5_, v_k_6_);
v_res_7_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7_, 0, _res.v0);
}
lean_dec_ref(v_k_6_);
lean_dec(v_j_5_);
return v_res_7_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_(lean_object* v_json_11_){
_start:
{
lean_object* v___x_12_; lean_object* v___y_13_; uint8_t v___y_14_; lean_object* v___x_15_; lean_object* v___y_16_; uint8_t v___y_17_; lean_object* v___x_18_; lean_object* v___y_19_; uint8_t v___y_20_; lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_12_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0(v_json_11_, v___x_12_);
v___y_13_ = _res.v0;
v___y_14_ = _res.v1;
}
v___x_15_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0(v_json_11_, v___x_15_);
v___y_16_ = _res.v0;
v___y_17_ = _res.v1;
}
v___x_18_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12__spec__0(v_json_11_, v___x_18_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
v___x_21_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_21_, 0, v___y_13_);
lean_ctor_set(v___x_21_, 1, v___y_16_);
lean_ctor_set(v___x_21_, 2, v___y_19_);
v_tag_22_ = 1;
struct lean_results_1 _res = {v___x_21_, v_tag_22_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12____boxed(lean_object* v_json_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_(v_json_23_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec(v_json_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34__spec__0(lean_object* v_a_27_, lean_object* v_a_28_){
_start:
{
if (!lean_is_scalar(v_a_27_))
{
lean_object* v_head_30_; lean_object* v_tail_31_; lean_object* v___x_32_; 
v_head_30_ = lean_ctor_get(v_a_27_, 0);
lean_inc(v_head_30_);
v_tail_31_ = lean_ctor_get(v_a_27_, 1);
lean_inc(v_tail_31_);
lean_dec_ref_known(v_a_27_, 2);
v___x_32_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_28_, v_head_30_);
v_a_27_ = v_tail_31_;
v_a_28_ = v___x_32_;
goto _start;
}
else
{
lean_object* v___x_29_; 
v___x_29_ = lean_array_to_list(v_a_28_);
return v___x_29_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34_(lean_object* v_x_36_){
_start:
{
lean_object* v_id_37_; lean_object* v_javascriptHash_38_; lean_object* v_props_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_id_37_ = lean_ctor_get(v_x_36_, 0);
v_javascriptHash_38_ = lean_ctor_get(v_x_36_, 1);
v_props_39_ = lean_ctor_get(v_x_36_, 2);
v___x_40_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_));
lean_inc(v_id_37_);
v___x_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_41_, 0, v___x_40_);
lean_ctor_set(v___x_41_, 1, v_id_37_);
v___x_42_ = lean_box(0);
v___x_43_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_41_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
v___x_44_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_));
lean_inc(v_javascriptHash_38_);
v___x_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
lean_ctor_set(v___x_45_, 1, v_javascriptHash_38_);
v___x_46_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
lean_ctor_set(v___x_46_, 1, v___x_42_);
v___x_47_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_));
lean_inc(v_props_39_);
v___x_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
lean_ctor_set(v___x_48_, 1, v_props_39_);
v___x_49_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
lean_ctor_set(v___x_49_, 1, v___x_42_);
v___x_50_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
lean_ctor_set(v___x_50_, 1, v___x_42_);
v___x_51_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_46_);
lean_ctor_set(v___x_51_, 1, v___x_50_);
v___x_52_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_43_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
v___x_53_ = ((lean_object*)(l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34_));
v___x_54_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34__spec__0(v___x_52_, v___x_53_);
v___x_55_ = l_Lean_Json_mkObj(v___x_54_);
lean_dec(v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34____boxed(lean_object* v_x_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34_(v_x_56_);
lean_dec_ref(v_x_56_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_enc_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_id_62_; uint64_t v_javascriptHash_63_; lean_object* v_props_64_; lean_object* v___x_65_; lean_object* v_fst_66_; lean_object* v_snd_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_81_; 
v_id_62_ = lean_ctor_get(v_a_60_, 0);
lean_inc(v_id_62_);
v_javascriptHash_63_ = lean_ctor_get_uint64(v_a_60_, sizeof(void*)*2);
v_props_64_ = lean_ctor_get(v_a_60_, 1);
lean_inc_ref(v_props_64_);
lean_dec_ref(v_a_60_);
v___x_65_ = lean_apply_1(v_props_64_, v_a_61_);
v_fst_66_ = lean_ctor_get(v___x_65_, 0);
v_snd_67_ = lean_ctor_get(v___x_65_, 1);
v_isSharedCheck_81_ = !lean_is_exclusive(v___x_65_);
if (v_isSharedCheck_81_ == 0)
{
v___x_69_ = v___x_65_;
v_isShared_70_ = v_isSharedCheck_81_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_snd_67_);
lean_inc(v_fst_66_);
lean_dec(v___x_65_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_81_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
uint8_t v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_79_; 
v___x_71_ = 1;
v___x_72_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_62_, v___x_71_);
v___x_73_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
v___x_74_ = lean_uint64_to_nat(v_javascriptHash_63_);
v___x_75_ = l_Lean_bignumToJson(v___x_74_);
lean_dec(v___x_74_);
v___x_76_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_76_, 0, v___x_73_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
lean_ctor_set(v___x_76_, 2, v_fst_66_);
v___x_77_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_34_(v___x_76_);
lean_dec_ref_known(v___x_76_, 3);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 0, v___x_77_);
v___x_79_ = v___x_69_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_77_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_snd_67_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
return v___x_79_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___redArg(lean_object* v_x_82_){
_start:
{
lean_inc_ref(v_x_82_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_x_82_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_x_82_);
lean_dec_ref(v_x_82_);
return _res;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___redArg___boxed(lean_object* v_x_83_){
_start:
{
lean_object* v_res_84_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___redArg(v_x_83_);
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
lean_dec_ref(v_x_83_);
return v_res_84_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0(lean_object* v_00_u03b1_85_, lean_object* v_x_86_, lean_object* v___y_87_){
_start:
{
lean_inc_ref(v_x_86_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_x_86_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_x_86_);
lean_dec_ref(v_x_86_);
return _res;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0___boxed(lean_object* v_00_u03b1_88_, lean_object* v_x_89_, lean_object* v___y_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1__spec__0(v_00_u03b1_88_, v_x_89_, v___y_90_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec_ref(v___y_90_);
lean_dec_ref(v_x_89_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg___lam__0_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object* v_props_92_, lean_object* v___y_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v_props_92_);
lean_ctor_set(v___x_94_, 1, v___y_93_);
return v___x_94_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object* v_j_95_){
_start:
{
lean_object* v___y_96_; uint8_t v___y_97_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_12_(v_j_95_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
uint8_t v_tag_98_; 
v_tag_98_ = 0;
struct lean_results_1 _res = {v___y_96_, v_tag_98_};
return _res;
}
else
{
lean_object* v_id_99_; lean_object* v_javascriptHash_100_; lean_object* v_props_101_; lean_object* v___y_102_; uint8_t v___y_103_; 
v_id_99_ = lean_ctor_get(v___y_96_, 0);
lean_inc(v_id_99_);
v_javascriptHash_100_ = lean_ctor_get(v___y_96_, 1);
lean_inc(v_javascriptHash_100_);
v_props_101_ = lean_ctor_get(v___y_96_, 2);
lean_inc(v_props_101_);
lean_dec(v___y_96_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_id_99_);
v___y_102_ = _res.v0;
v___y_103_ = _res.v1;
}
if (v___y_103_ == 0)
{
uint8_t v_tag_104_; 
lean_dec(v_props_101_);
lean_dec(v_javascriptHash_100_);
v_tag_104_ = 0;
struct lean_results_1 _res = {v___y_102_, v_tag_104_};
return _res;
}
else
{
lean_object* v___y_105_; uint8_t v___y_106_; 
{
struct lean_results_1 _res = l_Lean_UInt64_fromJson_x3f(v_javascriptHash_100_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
if (v___y_106_ == 0)
{
uint8_t v_tag_107_; 
lean_dec(v___y_102_);
lean_dec(v_props_101_);
v_tag_107_ = 0;
struct lean_results_1 _res = {v___y_105_, v_tag_107_};
return _res;
}
else
{
lean_object* v___f_108_; lean_object* v___x_109_; uint64_t v___x_110_; uint8_t v_tag_111_; 
v___f_108_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg___lam__0_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_), 2, 1);
lean_closure_set(v___f_108_, 0, v_props_101_);
v___x_109_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_109_, 0, v___y_102_);
lean_ctor_set(v___x_109_, 1, v___f_108_);
v___x_110_ = lean_unbox_uint64(v___y_105_);
lean_dec(v___y_105_);
lean_ctor_set_uint64(v___x_109_, sizeof(void*)*2, v___x_110_);
v_tag_111_ = 1;
struct lean_results_1 _res = {v___x_109_, v_tag_111_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1____boxed(lean_object* v_j_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(v_j_112_);
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
lean_dec(v_j_112_);
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object* v_j_114_, lean_object* v_a_115_){
_start:
{
return l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(v_j_114_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1____boxed(lean_object* v_j_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableWidgetInstance_dec_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(v_j_118_, v_a_119_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec_ref(v_a_119_);
lean_dec(v_j_118_);
return v_res_120_;
}
}
lean_object* runtime_initialize_Lean_Server_Rpc_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Widget_Types(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Rpc_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Widget_Types(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Rpc_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Widget_Types(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Rpc_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Widget_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Widget_Types(builtin);
}
#ifdef __cplusplus
}
#endif
