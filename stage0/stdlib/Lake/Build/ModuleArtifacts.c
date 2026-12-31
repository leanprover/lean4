// Lean compiler output
// Module: Lake.Build.ModuleArtifacts
// Imports: public import Lake.Config.Artifact import Lake.Util.JsonObject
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
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lake_ArtifactDescr_fromJson_x3f(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_lowerHexUInt64(uint64_t);
struct lean_results_1 l_Lean_Json_getObj_x3f(lean_object*);
lean_object* l_Lake_JsonObject_getJson_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lake_JsonObject_insertJson(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_oleanParts(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0(lean_object*);
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "l"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__0 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__0_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "b"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__1 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__1_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__2 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__2_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__3 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__3_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__4 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__4_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "o"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__5 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__5_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "i"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__6 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__6_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_toJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "rs"};
static const lean_object* l_Lake_ModuleOutputDescrs_toJson___closed__7 = (const lean_object*)&l_Lake_ModuleOutputDescrs_toJson___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_toJson(lean_object*);
static const lean_closure_object l_Lake_instToJsonModuleOutputDescrs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ModuleOutputDescrs_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToJsonModuleOutputDescrs___closed__0 = (const lean_object*)&l_Lake_instToJsonModuleOutputDescrs___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToJsonModuleOutputDescrs = (const lean_object*)&l_Lake_instToJsonModuleOutputDescrs___closed__0_value;
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___boxed(lean_object*);
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "property not found: o"};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__0 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__0_value;
static const lean_ctor_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__0_value)}};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__1 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__1_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "o: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__2 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__2_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "expected at least one 'o' (.olean) hash"};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__3 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__3_value;
static const lean_ctor_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__3_value)}};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__4 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__4_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "l: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__5 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__5_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "b: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__6 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__6_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "c: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__7 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__7_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "r: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__8 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__8_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "property not found: i"};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__9 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__9_value;
static const lean_ctor_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__9_value)}};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__10 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__10_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "i: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__11 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__11_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "rs: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__12 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__12_value;
static const lean_string_object l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "m: "};
static const lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__13 = (const lean_object*)&l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lake_ModuleOutputDescrs_fromJson_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___boxed(lean_object*);
static const lean_closure_object l_Lake_instFromJsonModuleOutputDescrs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ModuleOutputDescrs_fromJson_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instFromJsonModuleOutputDescrs___closed__0 = (const lean_object*)&l_Lake_instFromJsonModuleOutputDescrs___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instFromJsonModuleOutputDescrs = (const lean_object*)&l_Lake_instFromJsonModuleOutputDescrs___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_ModuleOutputArtifacts_descrs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_oleanParts(lean_object* v_self_1_){
_start:
{
lean_object* v_olean_2_; lean_object* v_oleanServer_x3f_3_; lean_object* v_oleanPrivate_x3f_4_; lean_object* v_descrs_6_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v_descrs_11_; 
v_olean_2_ = lean_ctor_get(v_self_1_, 0);
lean_inc_ref(v_olean_2_);
v_oleanServer_x3f_3_ = lean_ctor_get(v_self_1_, 1);
lean_inc(v_oleanServer_x3f_3_);
v_oleanPrivate_x3f_4_ = lean_ctor_get(v_self_1_, 2);
lean_inc(v_oleanPrivate_x3f_4_);
lean_dec_ref(v_self_1_);
v___x_9_ = lean_unsigned_to_nat(1u);
v___x_10_ = lean_mk_empty_array_with_capacity(v___x_9_);
v_descrs_11_ = lean_array_push(v___x_10_, v_olean_2_);
if (lean_obj_tag(v_oleanServer_x3f_3_) == 1)
{
lean_object* v_val_12_; lean_object* v_descrs_13_; 
v_val_12_ = lean_ctor_get(v_oleanServer_x3f_3_, 0);
lean_inc(v_val_12_);
lean_dec_ref_known(v_oleanServer_x3f_3_, 1);
v_descrs_13_ = lean_array_push(v_descrs_11_, v_val_12_);
v_descrs_6_ = v_descrs_13_;
goto v___jp_5_;
}
else
{
lean_dec(v_oleanServer_x3f_3_);
v_descrs_6_ = v_descrs_11_;
goto v___jp_5_;
}
v___jp_5_:
{
if (lean_obj_tag(v_oleanPrivate_x3f_4_) == 1)
{
lean_object* v_val_7_; lean_object* v_descrs_8_; 
v_val_7_ = lean_ctor_get(v_oleanPrivate_x3f_4_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v_oleanPrivate_x3f_4_, 1);
v_descrs_8_ = lean_array_push(v_descrs_6_, v_val_7_);
return v_descrs_8_;
}
else
{
lean_dec(v_oleanPrivate_x3f_4_);
return v_descrs_6_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0(size_t v_sz_15_, size_t v_i_16_, lean_object* v_bs_17_){
_start:
{
uint8_t v___x_18_; 
v___x_18_ = lean_usize_dec_lt(v_i_16_, v_sz_15_);
if (v___x_18_ == 0)
{
return v_bs_17_;
}
else
{
lean_object* v_v_19_; uint64_t v_hash_20_; lean_object* v_ext_21_; lean_object* v___x_22_; lean_object* v_bs_x27_23_; lean_object* v___y_25_; lean_object* v___x_31_; uint8_t v___x_32_; 
v_v_19_ = lean_array_uget_borrowed(v_bs_17_, v_i_16_);
v_hash_20_ = lean_ctor_get_uint64(v_v_19_, sizeof(void*)*1);
v_ext_21_ = lean_ctor_get(v_v_19_, 0);
lean_inc_ref(v_ext_21_);
v___x_22_ = lean_unsigned_to_nat(0u);
v_bs_x27_23_ = lean_array_uset(v_bs_17_, v_i_16_, v___x_22_);
v___x_31_ = lean_string_utf8_byte_size(v_ext_21_);
v___x_32_ = lean_nat_dec_eq(v___x_31_, v___x_22_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_33_ = l_Lake_lowerHexUInt64(v_hash_20_);
v___x_34_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_35_ = lean_string_append(v___x_33_, v___x_34_);
v___x_36_ = lean_string_append(v___x_35_, v_ext_21_);
lean_dec_ref(v_ext_21_);
v___y_25_ = v___x_36_;
goto v___jp_24_;
}
else
{
lean_object* v___x_37_; 
lean_dec_ref(v_ext_21_);
v___x_37_ = l_Lake_lowerHexUInt64(v_hash_20_);
v___y_25_ = v___x_37_;
goto v___jp_24_;
}
v___jp_24_:
{
lean_object* v___x_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; 
v___x_26_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_26_, 0, v___y_25_);
v___x_27_ = ((size_t)1ULL);
v___x_28_ = lean_usize_add(v_i_16_, v___x_27_);
v___x_29_ = lean_array_uset(v_bs_x27_23_, v_i_16_, v___x_26_);
v_i_16_ = v___x_28_;
v_bs_17_ = v___x_29_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___boxed(lean_object* v_sz_38_, lean_object* v_i_39_, lean_object* v_bs_40_){
_start:
{
size_t v_sz_boxed_41_; size_t v_i_boxed_42_; lean_object* v_res_43_; 
v_sz_boxed_41_ = lean_unbox_usize(v_sz_38_);
lean_dec(v_sz_38_);
v_i_boxed_42_ = lean_unbox_usize(v_i_39_);
lean_dec(v_i_39_);
v_res_43_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0(v_sz_boxed_41_, v_i_boxed_42_, v_bs_40_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0(lean_object* v_a_44_){
_start:
{
size_t v_sz_45_; size_t v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v_sz_45_ = lean_array_size(v_a_44_);
v___x_46_ = ((size_t)0ULL);
v___x_47_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0(v_sz_45_, v___x_46_, v_a_44_);
v___x_48_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_toJson(lean_object* v_self_57_){
_start:
{
lean_object* v___y_59_; lean_object* v___y_60_; lean_object* v___y_61_; uint8_t v_isModule_65_; lean_object* v_ilean_66_; lean_object* v_irSig_x3f_67_; lean_object* v_ir_x3f_68_; lean_object* v_c_x3f_69_; lean_object* v_bc_x3f_70_; lean_object* v_ltar_x3f_71_; lean_object* v_obj_73_; lean_object* v___y_88_; lean_object* v___y_89_; lean_object* v___y_90_; lean_object* v_obj_94_; lean_object* v___y_108_; lean_object* v___y_109_; lean_object* v___y_110_; lean_object* v_obj_114_; lean_object* v___y_128_; lean_object* v___y_129_; lean_object* v___y_130_; lean_object* v_obj_134_; lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; uint64_t v_hash_153_; lean_object* v_ext_154_; lean_object* v_obj_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v_obj_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v_obj_162_; lean_object* v___x_163_; lean_object* v___y_165_; lean_object* v___x_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v_isModule_65_ = lean_ctor_get_uint8(v_self_57_, sizeof(void*)*9);
v_ilean_66_ = lean_ctor_get(v_self_57_, 3);
v_irSig_x3f_67_ = lean_ctor_get(v_self_57_, 4);
lean_inc(v_irSig_x3f_67_);
v_ir_x3f_68_ = lean_ctor_get(v_self_57_, 5);
lean_inc(v_ir_x3f_68_);
v_c_x3f_69_ = lean_ctor_get(v_self_57_, 6);
lean_inc(v_c_x3f_69_);
v_bc_x3f_70_ = lean_ctor_get(v_self_57_, 7);
lean_inc(v_bc_x3f_70_);
v_ltar_x3f_71_ = lean_ctor_get(v_self_57_, 8);
lean_inc(v_ltar_x3f_71_);
v_hash_153_ = lean_ctor_get_uint64(v_ilean_66_, sizeof(void*)*1);
v_ext_154_ = lean_ctor_get(v_ilean_66_, 0);
lean_inc_ref(v_ext_154_);
v_obj_155_ = lean_box(1);
v___x_156_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__4));
v___x_157_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_157_, 0, v_isModule_65_);
v_obj_158_ = l_Lake_JsonObject_insertJson(v_obj_155_, v___x_156_, v___x_157_);
v___x_159_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__5));
v___x_160_ = l_Lake_ModuleOutputDescrs_oleanParts(v_self_57_);
v___x_161_ = l_Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0(v___x_160_);
v_obj_162_ = l_Lake_JsonObject_insertJson(v_obj_158_, v___x_159_, v___x_161_);
v___x_163_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__6));
v___x_180_ = lean_string_utf8_byte_size(v_ext_154_);
v___x_181_ = lean_unsigned_to_nat(0u);
v___x_182_ = lean_nat_dec_eq(v___x_180_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_183_ = l_Lake_lowerHexUInt64(v_hash_153_);
v___x_184_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_185_ = lean_string_append(v___x_183_, v___x_184_);
v___x_186_ = lean_string_append(v___x_185_, v_ext_154_);
lean_dec_ref(v_ext_154_);
v___y_165_ = v___x_186_;
goto v___jp_164_;
}
else
{
lean_object* v___x_187_; 
lean_dec_ref(v_ext_154_);
v___x_187_ = l_Lake_lowerHexUInt64(v_hash_153_);
v___y_165_ = v___x_187_;
goto v___jp_164_;
}
v___jp_58_:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_62_, 0, v___y_61_);
lean_inc_ref(v___y_60_);
v___x_63_ = l_Lake_JsonObject_insertJson(v___y_59_, v___y_60_, v___x_62_);
v___x_64_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
return v___x_64_;
}
v___jp_72_:
{
if (lean_obj_tag(v_ltar_x3f_71_) == 1)
{
lean_object* v_val_74_; uint64_t v_hash_75_; lean_object* v_ext_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v_val_74_ = lean_ctor_get(v_ltar_x3f_71_, 0);
lean_inc(v_val_74_);
lean_dec_ref_known(v_ltar_x3f_71_, 1);
v_hash_75_ = lean_ctor_get_uint64(v_val_74_, sizeof(void*)*1);
v_ext_76_ = lean_ctor_get(v_val_74_, 0);
lean_inc_ref(v_ext_76_);
lean_dec(v_val_74_);
v___x_77_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__0));
v___x_78_ = lean_string_utf8_byte_size(v_ext_76_);
v___x_79_ = lean_unsigned_to_nat(0u);
v___x_80_ = lean_nat_dec_eq(v___x_78_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_81_ = l_Lake_lowerHexUInt64(v_hash_75_);
v___x_82_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_83_ = lean_string_append(v___x_81_, v___x_82_);
v___x_84_ = lean_string_append(v___x_83_, v_ext_76_);
lean_dec_ref(v_ext_76_);
v___y_59_ = v_obj_73_;
v___y_60_ = v___x_77_;
v___y_61_ = v___x_84_;
goto v___jp_58_;
}
else
{
lean_object* v___x_85_; 
lean_dec_ref(v_ext_76_);
v___x_85_ = l_Lake_lowerHexUInt64(v_hash_75_);
v___y_59_ = v_obj_73_;
v___y_60_ = v___x_77_;
v___y_61_ = v___x_85_;
goto v___jp_58_;
}
}
else
{
lean_object* v___x_86_; 
lean_dec(v_ltar_x3f_71_);
v___x_86_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_86_, 0, v_obj_73_);
return v___x_86_;
}
}
v___jp_87_:
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_91_, 0, v___y_90_);
lean_inc_ref(v___y_88_);
v___x_92_ = l_Lake_JsonObject_insertJson(v___y_89_, v___y_88_, v___x_91_);
v_obj_73_ = v___x_92_;
goto v___jp_72_;
}
v___jp_93_:
{
if (lean_obj_tag(v_bc_x3f_70_) == 1)
{
lean_object* v_val_95_; uint64_t v_hash_96_; lean_object* v_ext_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; 
v_val_95_ = lean_ctor_get(v_bc_x3f_70_, 0);
lean_inc(v_val_95_);
lean_dec_ref_known(v_bc_x3f_70_, 1);
v_hash_96_ = lean_ctor_get_uint64(v_val_95_, sizeof(void*)*1);
v_ext_97_ = lean_ctor_get(v_val_95_, 0);
lean_inc_ref(v_ext_97_);
lean_dec(v_val_95_);
v___x_98_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__1));
v___x_99_ = lean_string_utf8_byte_size(v_ext_97_);
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_nat_dec_eq(v___x_99_, v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_102_ = l_Lake_lowerHexUInt64(v_hash_96_);
v___x_103_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_104_ = lean_string_append(v___x_102_, v___x_103_);
v___x_105_ = lean_string_append(v___x_104_, v_ext_97_);
lean_dec_ref(v_ext_97_);
v___y_88_ = v___x_98_;
v___y_89_ = v_obj_94_;
v___y_90_ = v___x_105_;
goto v___jp_87_;
}
else
{
lean_object* v___x_106_; 
lean_dec_ref(v_ext_97_);
v___x_106_ = l_Lake_lowerHexUInt64(v_hash_96_);
v___y_88_ = v___x_98_;
v___y_89_ = v_obj_94_;
v___y_90_ = v___x_106_;
goto v___jp_87_;
}
}
else
{
lean_dec(v_bc_x3f_70_);
v_obj_73_ = v_obj_94_;
goto v___jp_72_;
}
}
v___jp_107_:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_111_, 0, v___y_110_);
lean_inc_ref(v___y_108_);
v___x_112_ = l_Lake_JsonObject_insertJson(v___y_109_, v___y_108_, v___x_111_);
v_obj_94_ = v___x_112_;
goto v___jp_93_;
}
v___jp_113_:
{
if (lean_obj_tag(v_c_x3f_69_) == 1)
{
lean_object* v_val_115_; uint64_t v_hash_116_; lean_object* v_ext_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_val_115_ = lean_ctor_get(v_c_x3f_69_, 0);
lean_inc(v_val_115_);
lean_dec_ref_known(v_c_x3f_69_, 1);
v_hash_116_ = lean_ctor_get_uint64(v_val_115_, sizeof(void*)*1);
v_ext_117_ = lean_ctor_get(v_val_115_, 0);
lean_inc_ref(v_ext_117_);
lean_dec(v_val_115_);
v___x_118_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__2));
v___x_119_ = lean_string_utf8_byte_size(v_ext_117_);
v___x_120_ = lean_unsigned_to_nat(0u);
v___x_121_ = lean_nat_dec_eq(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_122_ = l_Lake_lowerHexUInt64(v_hash_116_);
v___x_123_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_124_ = lean_string_append(v___x_122_, v___x_123_);
v___x_125_ = lean_string_append(v___x_124_, v_ext_117_);
lean_dec_ref(v_ext_117_);
v___y_108_ = v___x_118_;
v___y_109_ = v_obj_114_;
v___y_110_ = v___x_125_;
goto v___jp_107_;
}
else
{
lean_object* v___x_126_; 
lean_dec_ref(v_ext_117_);
v___x_126_ = l_Lake_lowerHexUInt64(v_hash_116_);
v___y_108_ = v___x_118_;
v___y_109_ = v_obj_114_;
v___y_110_ = v___x_126_;
goto v___jp_107_;
}
}
else
{
lean_dec(v_c_x3f_69_);
v_obj_94_ = v_obj_114_;
goto v___jp_93_;
}
}
v___jp_127_:
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_131_, 0, v___y_130_);
lean_inc_ref(v___y_128_);
v___x_132_ = l_Lake_JsonObject_insertJson(v___y_129_, v___y_128_, v___x_131_);
v_obj_114_ = v___x_132_;
goto v___jp_113_;
}
v___jp_133_:
{
if (lean_obj_tag(v_ir_x3f_68_) == 1)
{
lean_object* v_val_135_; uint64_t v_hash_136_; lean_object* v_ext_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v___x_141_; 
v_val_135_ = lean_ctor_get(v_ir_x3f_68_, 0);
lean_inc(v_val_135_);
lean_dec_ref_known(v_ir_x3f_68_, 1);
v_hash_136_ = lean_ctor_get_uint64(v_val_135_, sizeof(void*)*1);
v_ext_137_ = lean_ctor_get(v_val_135_, 0);
lean_inc_ref(v_ext_137_);
lean_dec(v_val_135_);
v___x_138_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__3));
v___x_139_ = lean_string_utf8_byte_size(v_ext_137_);
v___x_140_ = lean_unsigned_to_nat(0u);
v___x_141_ = lean_nat_dec_eq(v___x_139_, v___x_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_142_ = l_Lake_lowerHexUInt64(v_hash_136_);
v___x_143_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_144_ = lean_string_append(v___x_142_, v___x_143_);
v___x_145_ = lean_string_append(v___x_144_, v_ext_137_);
lean_dec_ref(v_ext_137_);
v___y_128_ = v___x_138_;
v___y_129_ = v_obj_134_;
v___y_130_ = v___x_145_;
goto v___jp_127_;
}
else
{
lean_object* v___x_146_; 
lean_dec_ref(v_ext_137_);
v___x_146_ = l_Lake_lowerHexUInt64(v_hash_136_);
v___y_128_ = v___x_138_;
v___y_129_ = v_obj_134_;
v___y_130_ = v___x_146_;
goto v___jp_127_;
}
}
else
{
lean_dec(v_ir_x3f_68_);
v_obj_114_ = v_obj_134_;
goto v___jp_113_;
}
}
v___jp_147_:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_151_, 0, v___y_150_);
lean_inc_ref(v___y_148_);
v___x_152_ = l_Lake_JsonObject_insertJson(v___y_149_, v___y_148_, v___x_151_);
v_obj_134_ = v___x_152_;
goto v___jp_133_;
}
v___jp_164_:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_166_, 0, v___y_165_);
v___x_167_ = l_Lake_JsonObject_insertJson(v_obj_162_, v___x_163_, v___x_166_);
if (lean_obj_tag(v_irSig_x3f_67_) == 1)
{
lean_object* v_val_168_; uint64_t v_hash_169_; lean_object* v_ext_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v_val_168_ = lean_ctor_get(v_irSig_x3f_67_, 0);
lean_inc(v_val_168_);
lean_dec_ref_known(v_irSig_x3f_67_, 1);
v_hash_169_ = lean_ctor_get_uint64(v_val_168_, sizeof(void*)*1);
v_ext_170_ = lean_ctor_get(v_val_168_, 0);
lean_inc_ref(v_ext_170_);
lean_dec(v_val_168_);
v___x_171_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__7));
v___x_172_ = lean_string_utf8_byte_size(v_ext_170_);
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = lean_nat_dec_eq(v___x_172_, v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_175_ = l_Lake_lowerHexUInt64(v_hash_169_);
v___x_176_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_177_ = lean_string_append(v___x_175_, v___x_176_);
v___x_178_ = lean_string_append(v___x_177_, v_ext_170_);
lean_dec_ref(v_ext_170_);
v___y_148_ = v___x_171_;
v___y_149_ = v___x_167_;
v___y_150_ = v___x_178_;
goto v___jp_147_;
}
else
{
lean_object* v___x_179_; 
lean_dec_ref(v_ext_170_);
v___x_179_ = l_Lake_lowerHexUInt64(v_hash_169_);
v___y_148_ = v___x_171_;
v___y_149_ = v___x_167_;
v___y_150_ = v___x_179_;
goto v___jp_147_;
}
}
else
{
lean_dec(v_irSig_x3f_67_);
v_obj_134_ = v___x_167_;
goto v___jp_133_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(lean_object* v_x_192_){
_start:
{
if (lean_obj_tag(v_x_192_) == 0)
{
lean_object* v___x_193_; 
v___x_193_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_193_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_193_);
lean_dec_ref(v___x_193_);
return _res;
}
else
{
lean_object* v___y_194_; uint8_t v___y_195_; 
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_fromJson_x3f(v_x_192_);
v___y_194_ = _res.v0;
v___y_195_ = _res.v1;
}
if (v___y_195_ == 0)
{
uint8_t v_tag_196_; 
v_tag_196_ = 0;
struct lean_results_1 _res = {v___y_194_, v_tag_196_};
return _res;
}
else
{
lean_object* v___x_197_; uint8_t v_tag_198_; 
v___x_197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_197_, 0, v___y_194_);
v_tag_198_ = 1;
struct lean_results_1 _res = {v___x_197_, v_tag_198_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___boxed(lean_object* v_x_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_x_199_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_x_199_);
return v_res_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(lean_object* v_x_203_){
_start:
{
if (lean_obj_tag(v_x_203_) == 0)
{
lean_object* v___x_204_; 
v___x_204_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_204_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_204_);
lean_dec_ref(v___x_204_);
return _res;
}
else
{
lean_object* v___y_205_; uint8_t v___y_206_; 
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_x_203_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
uint8_t v_tag_207_; 
v_tag_207_ = 0;
struct lean_results_1 _res = {v___y_205_, v_tag_207_};
return _res;
}
else
{
lean_object* v___x_208_; uint8_t v_tag_209_; 
v___x_208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_208_, 0, v___y_205_);
v_tag_209_ = 1;
struct lean_results_1 _res = {v___x_208_, v_tag_209_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___boxed(lean_object* v_x_210_){
_start:
{
lean_object* v_res_211_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(v_x_210_);
v_res_211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_211_, 0, _res.v0);
}
lean_dec(v_x_210_);
return v_res_211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(size_t v_sz_212_, size_t v_i_213_, lean_object* v_bs_214_){
_start:
{
uint8_t v___x_215_; 
v___x_215_ = lean_usize_dec_lt(v_i_213_, v_sz_212_);
if (v___x_215_ == 0)
{
uint8_t v_tag_216_; 
v_tag_216_ = 1;
struct lean_results_1 _res = {v_bs_214_, v_tag_216_};
return _res;
}
else
{
lean_object* v_v_217_; lean_object* v___y_218_; uint8_t v___y_219_; 
v_v_217_ = lean_array_uget_borrowed(v_bs_214_, v_i_213_);
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_fromJson_x3f(v_v_217_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
uint8_t v_tag_220_; 
lean_dec_ref(v_bs_214_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v___y_218_, v_tag_220_};
return _res;
}
else
{
lean_object* v___x_221_; lean_object* v_bs_x27_222_; size_t v___x_223_; size_t v___x_224_; lean_object* v___x_225_; 
v___x_221_ = lean_unsigned_to_nat(0u);
v_bs_x27_222_ = lean_array_uset(v_bs_214_, v_i_213_, v___x_221_);
v___x_223_ = ((size_t)1ULL);
v___x_224_ = lean_usize_add(v_i_213_, v___x_223_);
v___x_225_ = lean_array_uset(v_bs_x27_222_, v_i_213_, v___y_218_);
v_i_213_ = v___x_224_;
v_bs_214_ = v___x_225_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0___boxed(lean_object* v_sz_228_, lean_object* v_i_229_, lean_object* v_bs_230_){
_start:
{
size_t v_sz_boxed_231_; size_t v_i_boxed_232_; lean_object* v_res_233_; 
v_sz_boxed_231_ = lean_unbox_usize(v_sz_228_);
lean_dec(v_sz_228_);
v_i_boxed_232_ = lean_unbox_usize(v_i_229_);
lean_dec(v_i_229_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(v_sz_boxed_231_, v_i_boxed_232_, v_bs_230_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
return v_res_233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(lean_object* v_x_236_){
_start:
{
if (lean_obj_tag(v_x_236_) == 4)
{
lean_object* v_elems_237_; size_t v_sz_238_; size_t v___x_239_; 
v_elems_237_ = lean_ctor_get(v_x_236_, 0);
lean_inc_ref(v_elems_237_);
lean_dec_ref_known(v_x_236_, 1);
v_sz_238_ = lean_array_size(v_elems_237_);
v___x_239_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(v_sz_238_, v___x_239_, v_elems_237_);
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v_tag_248_; 
v___x_242_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0));
v___x_243_ = lean_unsigned_to_nat(80u);
v___x_244_ = l_Lean_Json_pretty(v_x_236_, v___x_243_);
v___x_245_ = lean_string_append(v___x_242_, v___x_244_);
lean_dec_ref(v___x_244_);
v___x_246_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1));
v___x_247_ = lean_string_append(v___x_245_, v___x_246_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___boxed(lean_object* v_x_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(v_x_249_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_ModuleOutputDescrs_fromJson_x3f(lean_object* v_val_268_){
_start:
{
lean_object* v___y_269_; uint8_t v___y_270_; 
{
struct lean_results_1 _res = l_Lean_Json_getObj_x3f(v_val_268_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
uint8_t v_tag_271_; 
v_tag_271_ = 0;
struct lean_results_1 _res = {v___y_269_, v_tag_271_};
return _res;
}
else
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__5));
v___x_273_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_272_);
if (!lean_is_scalar(v___x_273_))
{
lean_object* v_val_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_429_; 
v_val_275_ = lean_ctor_get(v___x_273_, 0);
v_isSharedCheck_429_ = !lean_is_exclusive(v___x_273_);
if (v_isSharedCheck_429_ == 0)
{
v___x_277_ = v___x_273_;
v_isShared_278_ = v_isSharedCheck_429_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_val_275_);
lean_dec(v___x_273_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_429_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___y_279_; uint8_t v___y_280_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(v_val_275_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v_tag_283_; 
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_281_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__2));
v___x_282_ = lean_string_append(v___x_281_, v___y_279_);
lean_dec(v___y_279_);
v_tag_283_ = 0;
struct lean_results_1 _res = {v___x_282_, v_tag_283_};
return _res;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_array_get_size(v___y_279_);
v___x_286_ = lean_nat_dec_lt(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; 
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_287_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_287_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_287_);
lean_dec_ref(v___x_287_);
return _res;
}
else
{
lean_object* v___x_288_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___y_292_; lean_object* v___y_293_; uint8_t v___y_294_; lean_object* v___y_295_; lean_object* v___y_296_; lean_object* v___y_297_; lean_object* v___y_298_; lean_object* v___y_302_; lean_object* v___y_303_; uint8_t v___y_304_; lean_object* v___y_305_; lean_object* v___y_306_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___y_309_; lean_object* v___y_318_; lean_object* v___y_319_; lean_object* v___y_320_; lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_323_; uint8_t v___y_324_; lean_object* v___y_331_; lean_object* v___y_332_; lean_object* v___y_333_; lean_object* v___y_334_; lean_object* v___y_335_; lean_object* v___y_336_; lean_object* v_a_337_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v___y_345_; lean_object* v___y_346_; lean_object* v___y_347_; lean_object* v_a_348_; lean_object* v___y_359_; lean_object* v___y_360_; lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v_a_363_; lean_object* v___y_374_; lean_object* v___y_375_; lean_object* v___y_376_; lean_object* v_a_377_; lean_object* v___y_388_; lean_object* v___y_389_; lean_object* v_a_390_; lean_object* v_a_401_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_288_ = lean_array_fget(v___y_279_, v___x_284_);
v___x_420_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__4));
v___x_421_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_420_);
if (!lean_is_scalar(v___x_421_))
{
lean_object* v_val_423_; lean_object* v___y_424_; uint8_t v___y_425_; 
v_val_423_ = lean_ctor_get(v___x_421_, 0);
lean_inc(v_val_423_);
lean_dec_ref_known(v___x_421_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(v_val_423_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
lean_dec(v_val_423_);
if (v___y_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v_tag_428_; 
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_426_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__13));
v___x_427_ = lean_string_append(v___x_426_, v___y_424_);
lean_dec(v___y_424_);
v_tag_428_ = 0;
struct lean_results_1 _res = {v___x_427_, v_tag_428_};
return _res;
}
else
{
v_a_401_ = v___y_424_;
goto v___jp_400_;
}
}
else
{
lean_object* v___x_422_; 
v___x_422_ = lean_box(0);
v_a_401_ = v___x_422_;
goto v___jp_400_;
}
v___jp_289_:
{
lean_object* v___x_299_; uint8_t v_tag_300_; 
v___x_299_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_299_, 0, v___x_288_);
lean_ctor_set(v___x_299_, 1, v___y_296_);
lean_ctor_set(v___x_299_, 2, v___y_298_);
lean_ctor_set(v___x_299_, 3, v___y_290_);
lean_ctor_set(v___x_299_, 4, v___y_293_);
lean_ctor_set(v___x_299_, 5, v___y_292_);
lean_ctor_set(v___x_299_, 6, v___y_297_);
lean_ctor_set(v___x_299_, 7, v___y_295_);
lean_ctor_set(v___x_299_, 8, v___y_291_);
lean_ctor_set_uint8(v___x_299_, sizeof(void*)*9, v___y_294_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
v___jp_301_:
{
lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_310_ = lean_unsigned_to_nat(2u);
v___x_311_ = lean_nat_dec_lt(v___x_310_, v___x_285_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; 
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
v___x_312_ = lean_box(0);
v___y_290_ = v___y_302_;
v___y_291_ = v___y_303_;
v___y_292_ = v___y_306_;
v___y_293_ = v___y_305_;
v___y_294_ = v___y_304_;
v___y_295_ = v___y_307_;
v___y_296_ = v___y_309_;
v___y_297_ = v___y_308_;
v___y_298_ = v___x_312_;
goto v___jp_289_;
}
else
{
lean_object* v___x_313_; lean_object* v___x_315_; 
v___x_313_ = lean_array_fget(v___y_279_, v___x_310_);
lean_dec(v___y_279_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_313_);
v___x_315_ = v___x_277_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_313_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
v___y_290_ = v___y_302_;
v___y_291_ = v___y_303_;
v___y_292_ = v___y_306_;
v___y_293_ = v___y_305_;
v___y_294_ = v___y_304_;
v___y_295_ = v___y_307_;
v___y_296_ = v___y_309_;
v___y_297_ = v___y_308_;
v___y_298_ = v___x_315_;
goto v___jp_289_;
}
}
}
v___jp_317_:
{
lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = lean_unsigned_to_nat(1u);
v___x_326_ = lean_nat_dec_lt(v___x_325_, v___x_285_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; 
v___x_327_ = lean_box(0);
v___y_302_ = v___y_318_;
v___y_303_ = v___y_319_;
v___y_304_ = v___y_324_;
v___y_305_ = v___y_321_;
v___y_306_ = v___y_320_;
v___y_307_ = v___y_322_;
v___y_308_ = v___y_323_;
v___y_309_ = v___x_327_;
goto v___jp_301_;
}
else
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = lean_array_fget_borrowed(v___y_279_, v___x_325_);
lean_inc(v___x_328_);
v___x_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
v___y_302_ = v___y_318_;
v___y_303_ = v___y_319_;
v___y_304_ = v___y_324_;
v___y_305_ = v___y_321_;
v___y_306_ = v___y_320_;
v___y_307_ = v___y_322_;
v___y_308_ = v___y_323_;
v___y_309_ = v___x_329_;
goto v___jp_301_;
}
}
v___jp_330_:
{
if (!lean_is_scalar(v___y_332_))
{
lean_object* v_val_340_; uint8_t v___x_341_; 
v_val_340_ = lean_ctor_get(v___y_332_, 0);
lean_inc(v_val_340_);
lean_dec_ref_known(v___y_332_, 1);
v___x_341_ = lean_unbox(v_val_340_);
lean_dec(v_val_340_);
v___y_318_ = v___y_331_;
v___y_319_ = v_a_337_;
v___y_320_ = v___y_334_;
v___y_321_ = v___y_333_;
v___y_322_ = v___y_335_;
v___y_323_ = v___y_336_;
v___y_324_ = v___x_341_;
goto v___jp_317_;
}
else
{
lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_338_ = lean_unsigned_to_nat(1u);
v___x_339_ = lean_nat_dec_lt(v___x_338_, v___x_285_);
v___y_318_ = v___y_331_;
v___y_319_ = v_a_337_;
v___y_320_ = v___y_334_;
v___y_321_ = v___y_333_;
v___y_322_ = v___y_335_;
v___y_323_ = v___y_336_;
v___y_324_ = v___x_339_;
goto v___jp_317_;
}
}
v___jp_342_:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__0));
v___x_350_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_349_);
lean_dec(v___y_269_);
if (!lean_is_scalar(v___x_350_))
{
lean_object* v_val_352_; lean_object* v___y_353_; uint8_t v___y_354_; 
v_val_352_ = lean_ctor_get(v___x_350_, 0);
lean_inc(v_val_352_);
lean_dec_ref_known(v___x_350_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_352_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
lean_dec(v_val_352_);
if (v___y_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v_tag_357_; 
lean_dec(v_a_348_);
lean_dec(v___y_347_);
lean_dec(v___y_346_);
lean_dec(v___y_345_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
v___x_355_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__5));
v___x_356_ = lean_string_append(v___x_355_, v___y_353_);
lean_dec(v___y_353_);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
else
{
v___y_331_ = v___y_343_;
v___y_332_ = v___y_344_;
v___y_333_ = v___y_346_;
v___y_334_ = v___y_345_;
v___y_335_ = v_a_348_;
v___y_336_ = v___y_347_;
v_a_337_ = v___y_353_;
goto v___jp_330_;
}
}
else
{
lean_object* v___x_351_; 
v___x_351_ = lean_box(0);
v___y_331_ = v___y_343_;
v___y_332_ = v___y_344_;
v___y_333_ = v___y_346_;
v___y_334_ = v___y_345_;
v___y_335_ = v_a_348_;
v___y_336_ = v___y_347_;
v_a_337_ = v___x_351_;
goto v___jp_330_;
}
}
v___jp_358_:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__1));
v___x_365_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_364_);
if (!lean_is_scalar(v___x_365_))
{
lean_object* v_val_367_; lean_object* v___y_368_; uint8_t v___y_369_; 
v_val_367_ = lean_ctor_get(v___x_365_, 0);
lean_inc(v_val_367_);
lean_dec_ref_known(v___x_365_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_367_);
v___y_368_ = _res.v0;
v___y_369_ = _res.v1;
}
lean_dec(v_val_367_);
if (v___y_369_ == 0)
{
lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v_tag_372_; 
lean_dec(v_a_363_);
lean_dec(v___y_362_);
lean_dec(v___y_361_);
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_370_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__6));
v___x_371_ = lean_string_append(v___x_370_, v___y_368_);
lean_dec(v___y_368_);
v_tag_372_ = 0;
struct lean_results_1 _res = {v___x_371_, v_tag_372_};
return _res;
}
else
{
v___y_343_ = v___y_359_;
v___y_344_ = v___y_360_;
v___y_345_ = v___y_362_;
v___y_346_ = v___y_361_;
v___y_347_ = v_a_363_;
v_a_348_ = v___y_368_;
goto v___jp_342_;
}
}
else
{
lean_object* v___x_366_; 
v___x_366_ = lean_box(0);
v___y_343_ = v___y_359_;
v___y_344_ = v___y_360_;
v___y_345_ = v___y_362_;
v___y_346_ = v___y_361_;
v___y_347_ = v_a_363_;
v_a_348_ = v___x_366_;
goto v___jp_342_;
}
}
v___jp_373_:
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__2));
v___x_379_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_378_);
if (!lean_is_scalar(v___x_379_))
{
lean_object* v_val_381_; lean_object* v___y_382_; uint8_t v___y_383_; 
v_val_381_ = lean_ctor_get(v___x_379_, 0);
lean_inc(v_val_381_);
lean_dec_ref_known(v___x_379_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_381_);
v___y_382_ = _res.v0;
v___y_383_ = _res.v1;
}
lean_dec(v_val_381_);
if (v___y_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v_tag_386_; 
lean_dec(v_a_377_);
lean_dec(v___y_376_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_384_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__7));
v___x_385_ = lean_string_append(v___x_384_, v___y_382_);
lean_dec(v___y_382_);
v_tag_386_ = 0;
struct lean_results_1 _res = {v___x_385_, v_tag_386_};
return _res;
}
else
{
v___y_359_ = v___y_374_;
v___y_360_ = v___y_375_;
v___y_361_ = v___y_376_;
v___y_362_ = v_a_377_;
v_a_363_ = v___y_382_;
goto v___jp_358_;
}
}
else
{
lean_object* v___x_380_; 
v___x_380_ = lean_box(0);
v___y_359_ = v___y_374_;
v___y_360_ = v___y_375_;
v___y_361_ = v___y_376_;
v___y_362_ = v_a_377_;
v_a_363_ = v___x_380_;
goto v___jp_358_;
}
}
v___jp_387_:
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__3));
v___x_392_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_391_);
if (!lean_is_scalar(v___x_392_))
{
lean_object* v_val_394_; lean_object* v___y_395_; uint8_t v___y_396_; 
v_val_394_ = lean_ctor_get(v___x_392_, 0);
lean_inc(v_val_394_);
lean_dec_ref_known(v___x_392_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_394_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
lean_dec(v_val_394_);
if (v___y_396_ == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v_tag_399_; 
lean_dec(v_a_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_397_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__8));
v___x_398_ = lean_string_append(v___x_397_, v___y_395_);
lean_dec(v___y_395_);
v_tag_399_ = 0;
struct lean_results_1 _res = {v___x_398_, v_tag_399_};
return _res;
}
else
{
v___y_374_ = v___y_388_;
v___y_375_ = v___y_389_;
v___y_376_ = v_a_390_;
v_a_377_ = v___y_395_;
goto v___jp_373_;
}
}
else
{
lean_object* v___x_393_; 
v___x_393_ = lean_box(0);
v___y_374_ = v___y_388_;
v___y_375_ = v___y_389_;
v___y_376_ = v_a_390_;
v_a_377_ = v___x_393_;
goto v___jp_373_;
}
}
v___jp_400_:
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__6));
v___x_403_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_402_);
if (!lean_is_scalar(v___x_403_))
{
lean_object* v_val_405_; lean_object* v___y_406_; uint8_t v___y_407_; 
v_val_405_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_val_405_);
lean_dec_ref_known(v___x_403_, 1);
{
struct lean_results_1 _res = l_Lake_ArtifactDescr_fromJson_x3f(v_val_405_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
lean_dec(v_val_405_);
if (v___y_407_ == 0)
{
lean_object* v___x_408_; lean_object* v___x_409_; uint8_t v_tag_410_; 
lean_dec(v_a_401_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_408_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__11));
v___x_409_ = lean_string_append(v___x_408_, v___y_406_);
lean_dec(v___y_406_);
v_tag_410_ = 0;
struct lean_results_1 _res = {v___x_409_, v_tag_410_};
return _res;
}
else
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__7));
v___x_412_ = l_Lake_JsonObject_getJson_x3f(v___y_269_, v___x_411_);
if (!lean_is_scalar(v___x_412_))
{
lean_object* v_val_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v_val_414_ = lean_ctor_get(v___x_412_, 0);
lean_inc(v_val_414_);
lean_dec_ref_known(v___x_412_, 1);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_414_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
lean_dec(v_val_414_);
if (v___y_416_ == 0)
{
lean_object* v___x_417_; lean_object* v___x_418_; uint8_t v_tag_419_; 
lean_dec(v___y_406_);
lean_dec(v_a_401_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_417_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__12));
v___x_418_ = lean_string_append(v___x_417_, v___y_415_);
lean_dec(v___y_415_);
v_tag_419_ = 0;
struct lean_results_1 _res = {v___x_418_, v_tag_419_};
return _res;
}
else
{
v___y_388_ = v___y_406_;
v___y_389_ = v_a_401_;
v_a_390_ = v___y_415_;
goto v___jp_387_;
}
}
else
{
lean_object* v___x_413_; 
v___x_413_ = lean_box(0);
v___y_388_ = v___y_406_;
v___y_389_ = v_a_401_;
v_a_390_ = v___x_413_;
goto v___jp_387_;
}
}
}
else
{
lean_object* v___x_404_; 
lean_dec(v_a_401_);
lean_dec(v___x_288_);
lean_dec(v___y_279_);
lean_del_object(v___x_277_);
lean_dec(v___y_269_);
v___x_404_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__10));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_404_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_404_);
lean_dec_ref(v___x_404_);
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_274_; 
lean_dec(v___y_269_);
v___x_274_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_274_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_274_);
lean_dec_ref(v___x_274_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f___boxed(lean_object* v_val_430_){
_start:
{
lean_object* v_res_431_; 
{
struct lean_results_1 _res = l_Lake_ModuleOutputDescrs_fromJson_x3f(v_val_430_);
v_res_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_431_, 0, _res.v0);
}
lean_dec(v_val_430_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleOutputArtifacts_descrs(lean_object* v_arts_434_){
_start:
{
lean_object* v_olean_435_; uint8_t v_isModule_436_; lean_object* v_oleanServer_x3f_437_; lean_object* v_oleanPrivate_x3f_438_; lean_object* v_ilean_439_; lean_object* v_irSig_x3f_440_; lean_object* v_ir_x3f_441_; lean_object* v_c_x3f_442_; lean_object* v_bc_x3f_443_; lean_object* v_ltar_x3f_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_558_; 
v_olean_435_ = lean_ctor_get(v_arts_434_, 0);
v_isModule_436_ = lean_ctor_get_uint8(v_arts_434_, sizeof(void*)*9);
v_oleanServer_x3f_437_ = lean_ctor_get(v_arts_434_, 1);
v_oleanPrivate_x3f_438_ = lean_ctor_get(v_arts_434_, 2);
v_ilean_439_ = lean_ctor_get(v_arts_434_, 3);
v_irSig_x3f_440_ = lean_ctor_get(v_arts_434_, 4);
v_ir_x3f_441_ = lean_ctor_get(v_arts_434_, 5);
v_c_x3f_442_ = lean_ctor_get(v_arts_434_, 6);
v_bc_x3f_443_ = lean_ctor_get(v_arts_434_, 7);
v_ltar_x3f_444_ = lean_ctor_get(v_arts_434_, 8);
v_isSharedCheck_558_ = !lean_is_exclusive(v_arts_434_);
if (v_isSharedCheck_558_ == 0)
{
v___x_446_ = v_arts_434_;
v_isShared_447_ = v_isSharedCheck_558_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_ltar_x3f_444_);
lean_inc(v_bc_x3f_443_);
lean_inc(v_c_x3f_442_);
lean_inc(v_ir_x3f_441_);
lean_inc(v_irSig_x3f_440_);
lean_inc(v_ilean_439_);
lean_inc(v_oleanPrivate_x3f_438_);
lean_inc(v_oleanServer_x3f_437_);
lean_inc(v_olean_435_);
lean_dec(v_arts_434_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_558_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v_descr_448_; lean_object* v___y_450_; lean_object* v___y_451_; lean_object* v___y_452_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___y_478_; lean_object* v___y_479_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v___y_537_; 
v_descr_448_ = lean_ctor_get(v_olean_435_, 0);
lean_inc_ref(v_descr_448_);
lean_dec_ref(v_olean_435_);
if (!lean_is_scalar(v_oleanServer_x3f_437_))
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_557_; 
v_val_549_ = lean_ctor_get(v_oleanServer_x3f_437_, 0);
v_isSharedCheck_557_ = !lean_is_exclusive(v_oleanServer_x3f_437_);
if (v_isSharedCheck_557_ == 0)
{
v___x_551_ = v_oleanServer_x3f_437_;
v_isShared_552_ = v_isSharedCheck_557_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v_oleanServer_x3f_437_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_557_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v_descr_553_; lean_object* v___x_555_; 
v_descr_553_ = lean_ctor_get(v_val_549_, 0);
lean_inc_ref(v_descr_553_);
lean_dec(v_val_549_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 0, v_descr_553_);
v___x_555_ = v___x_551_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_descr_553_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
v___y_537_ = v___x_555_;
goto v___jp_536_;
}
}
}
else
{
lean_object* v___x_548_; 
v___x_548_ = lean_box(0);
v___y_537_ = v___x_548_;
goto v___jp_536_;
}
v___jp_449_:
{
if (!lean_is_scalar(v_ltar_x3f_444_))
{
lean_object* v_val_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_472_; 
v_val_461_ = lean_ctor_get(v_ltar_x3f_444_, 0);
v_isSharedCheck_472_ = !lean_is_exclusive(v_ltar_x3f_444_);
if (v_isSharedCheck_472_ == 0)
{
v___x_463_ = v_ltar_x3f_444_;
v_isShared_464_ = v_isSharedCheck_472_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_val_461_);
lean_dec(v_ltar_x3f_444_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_472_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v_descr_465_; lean_object* v___x_467_; 
v_descr_465_ = lean_ctor_get(v_val_461_, 0);
lean_inc_ref(v_descr_465_);
lean_dec(v_val_461_);
if (v_isShared_464_ == 0)
{
lean_ctor_set(v___x_463_, 0, v_descr_465_);
v___x_467_ = v___x_463_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_descr_465_);
v___x_467_ = v_reuseFailAlloc_471_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
lean_object* v___x_469_; 
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 8, v___x_467_);
lean_ctor_set(v___x_446_, 7, v___y_456_);
lean_ctor_set(v___x_446_, 6, v___y_455_);
lean_ctor_set(v___x_446_, 5, v___y_453_);
lean_ctor_set(v___x_446_, 4, v___y_452_);
lean_ctor_set(v___x_446_, 3, v___y_450_);
lean_ctor_set(v___x_446_, 2, v___y_451_);
lean_ctor_set(v___x_446_, 1, v___y_454_);
lean_ctor_set(v___x_446_, 0, v_descr_448_);
v___x_469_ = v___x_446_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_descr_448_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v___y_454_);
lean_ctor_set(v_reuseFailAlloc_470_, 2, v___y_451_);
lean_ctor_set(v_reuseFailAlloc_470_, 3, v___y_450_);
lean_ctor_set(v_reuseFailAlloc_470_, 4, v___y_452_);
lean_ctor_set(v_reuseFailAlloc_470_, 5, v___y_453_);
lean_ctor_set(v_reuseFailAlloc_470_, 6, v___y_455_);
lean_ctor_set(v_reuseFailAlloc_470_, 7, v___y_456_);
lean_ctor_set(v_reuseFailAlloc_470_, 8, v___x_467_);
lean_ctor_set_uint8(v_reuseFailAlloc_470_, sizeof(void*)*9, v_isModule_436_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
else
{
lean_object* v___x_457_; lean_object* v___x_459_; 
v___x_457_ = lean_box(0);
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 8, v___x_457_);
lean_ctor_set(v___x_446_, 7, v___y_456_);
lean_ctor_set(v___x_446_, 6, v___y_455_);
lean_ctor_set(v___x_446_, 5, v___y_453_);
lean_ctor_set(v___x_446_, 4, v___y_452_);
lean_ctor_set(v___x_446_, 3, v___y_450_);
lean_ctor_set(v___x_446_, 2, v___y_451_);
lean_ctor_set(v___x_446_, 1, v___y_454_);
lean_ctor_set(v___x_446_, 0, v_descr_448_);
v___x_459_ = v___x_446_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v_descr_448_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v___y_454_);
lean_ctor_set(v_reuseFailAlloc_460_, 2, v___y_451_);
lean_ctor_set(v_reuseFailAlloc_460_, 3, v___y_450_);
lean_ctor_set(v_reuseFailAlloc_460_, 4, v___y_452_);
lean_ctor_set(v_reuseFailAlloc_460_, 5, v___y_453_);
lean_ctor_set(v_reuseFailAlloc_460_, 6, v___y_455_);
lean_ctor_set(v_reuseFailAlloc_460_, 7, v___y_456_);
lean_ctor_set(v_reuseFailAlloc_460_, 8, v___x_457_);
lean_ctor_set_uint8(v_reuseFailAlloc_460_, sizeof(void*)*9, v_isModule_436_);
v___x_459_ = v_reuseFailAlloc_460_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
return v___x_459_;
}
}
}
v___jp_473_:
{
if (!lean_is_scalar(v_bc_x3f_443_))
{
lean_object* v_val_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_489_; 
v_val_481_ = lean_ctor_get(v_bc_x3f_443_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v_bc_x3f_443_);
if (v_isSharedCheck_489_ == 0)
{
v___x_483_ = v_bc_x3f_443_;
v_isShared_484_ = v_isSharedCheck_489_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_val_481_);
lean_dec(v_bc_x3f_443_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_489_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v_descr_485_; lean_object* v___x_487_; 
v_descr_485_ = lean_ctor_get(v_val_481_, 0);
lean_inc_ref(v_descr_485_);
lean_dec(v_val_481_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 0, v_descr_485_);
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_descr_485_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
v___y_450_ = v___y_475_;
v___y_451_ = v___y_474_;
v___y_452_ = v___y_476_;
v___y_453_ = v___y_478_;
v___y_454_ = v___y_477_;
v___y_455_ = v___y_479_;
v___y_456_ = v___x_487_;
goto v___jp_449_;
}
}
}
else
{
lean_object* v___x_480_; 
v___x_480_ = lean_box(0);
v___y_450_ = v___y_475_;
v___y_451_ = v___y_474_;
v___y_452_ = v___y_476_;
v___y_453_ = v___y_478_;
v___y_454_ = v___y_477_;
v___y_455_ = v___y_479_;
v___y_456_ = v___x_480_;
goto v___jp_449_;
}
}
v___jp_490_:
{
if (!lean_is_scalar(v_c_x3f_442_))
{
lean_object* v_val_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_505_; 
v_val_497_ = lean_ctor_get(v_c_x3f_442_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v_c_x3f_442_);
if (v_isSharedCheck_505_ == 0)
{
v___x_499_ = v_c_x3f_442_;
v_isShared_500_ = v_isSharedCheck_505_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_val_497_);
lean_dec(v_c_x3f_442_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_505_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v_descr_501_; lean_object* v___x_503_; 
v_descr_501_ = lean_ctor_get(v_val_497_, 0);
lean_inc_ref(v_descr_501_);
lean_dec(v_val_497_);
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 0, v_descr_501_);
v___x_503_ = v___x_499_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_descr_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
v___y_474_ = v___y_492_;
v___y_475_ = v___y_491_;
v___y_476_ = v___y_493_;
v___y_477_ = v___y_494_;
v___y_478_ = v___y_495_;
v___y_479_ = v___x_503_;
goto v___jp_473_;
}
}
}
else
{
lean_object* v___x_496_; 
v___x_496_ = lean_box(0);
v___y_474_ = v___y_492_;
v___y_475_ = v___y_491_;
v___y_476_ = v___y_493_;
v___y_477_ = v___y_494_;
v___y_478_ = v___y_495_;
v___y_479_ = v___x_496_;
goto v___jp_473_;
}
}
v___jp_506_:
{
if (!lean_is_scalar(v_ir_x3f_441_))
{
lean_object* v_val_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_520_; 
v_val_512_ = lean_ctor_get(v_ir_x3f_441_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v_ir_x3f_441_);
if (v_isSharedCheck_520_ == 0)
{
v___x_514_ = v_ir_x3f_441_;
v_isShared_515_ = v_isSharedCheck_520_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_val_512_);
lean_dec(v_ir_x3f_441_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_520_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v_descr_516_; lean_object* v___x_518_; 
v_descr_516_ = lean_ctor_get(v_val_512_, 0);
lean_inc_ref(v_descr_516_);
lean_dec(v_val_512_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v_descr_516_);
v___x_518_ = v___x_514_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_descr_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
v___y_491_ = v___y_508_;
v___y_492_ = v___y_507_;
v___y_493_ = v___y_510_;
v___y_494_ = v___y_509_;
v___y_495_ = v___x_518_;
goto v___jp_490_;
}
}
}
else
{
lean_object* v___x_511_; 
v___x_511_ = lean_box(0);
v___y_491_ = v___y_508_;
v___y_492_ = v___y_507_;
v___y_493_ = v___y_510_;
v___y_494_ = v___y_509_;
v___y_495_ = v___x_511_;
goto v___jp_490_;
}
}
v___jp_521_:
{
if (!lean_is_scalar(v_irSig_x3f_440_))
{
lean_object* v_val_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_535_; 
v_val_526_ = lean_ctor_get(v_irSig_x3f_440_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v_irSig_x3f_440_);
if (v_isSharedCheck_535_ == 0)
{
v___x_528_ = v_irSig_x3f_440_;
v_isShared_529_ = v_isSharedCheck_535_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_val_526_);
lean_dec(v_irSig_x3f_440_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_535_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_descr_530_; lean_object* v_descr_531_; lean_object* v___x_533_; 
v_descr_530_ = lean_ctor_get(v_ilean_439_, 0);
lean_inc_ref(v_descr_530_);
lean_dec_ref(v_ilean_439_);
v_descr_531_ = lean_ctor_get(v_val_526_, 0);
lean_inc_ref(v_descr_531_);
lean_dec(v_val_526_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 0, v_descr_531_);
v___x_533_ = v___x_528_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_descr_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
v___y_507_ = v___y_523_;
v___y_508_ = v_descr_530_;
v___y_509_ = v___y_522_;
v___y_510_ = v___x_533_;
goto v___jp_506_;
}
}
}
else
{
lean_object* v_descr_524_; lean_object* v___x_525_; 
v_descr_524_ = lean_ctor_get(v_ilean_439_, 0);
lean_inc_ref(v_descr_524_);
lean_dec_ref(v_ilean_439_);
v___x_525_ = lean_box(0);
v___y_507_ = v___y_523_;
v___y_508_ = v_descr_524_;
v___y_509_ = v___y_522_;
v___y_510_ = v___x_525_;
goto v___jp_506_;
}
}
v___jp_536_:
{
if (!lean_is_scalar(v_oleanPrivate_x3f_438_))
{
lean_object* v_val_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_547_; 
v_val_539_ = lean_ctor_get(v_oleanPrivate_x3f_438_, 0);
v_isSharedCheck_547_ = !lean_is_exclusive(v_oleanPrivate_x3f_438_);
if (v_isSharedCheck_547_ == 0)
{
v___x_541_ = v_oleanPrivate_x3f_438_;
v_isShared_542_ = v_isSharedCheck_547_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_val_539_);
lean_dec(v_oleanPrivate_x3f_438_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_547_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v_descr_543_; lean_object* v___x_545_; 
v_descr_543_ = lean_ctor_get(v_val_539_, 0);
lean_inc_ref(v_descr_543_);
lean_dec(v_val_539_);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 0, v_descr_543_);
v___x_545_ = v___x_541_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_descr_543_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
v___y_522_ = v___y_537_;
v___y_523_ = v___x_545_;
goto v___jp_521_;
}
}
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_box(0);
v___y_522_ = v___y_537_;
v___y_523_ = v___x_538_;
goto v___jp_521_;
}
}
}
}
}
lean_object* runtime_initialize_Lake_Config_Artifact(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_JsonObject(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_ModuleArtifacts(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Artifact(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_ModuleArtifacts(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Artifact(uint8_t builtin);
lean_object* initialize_Lake_Util_JsonObject(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_ModuleArtifacts(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Artifact(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_JsonObject(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_ModuleArtifacts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_ModuleArtifacts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_ModuleArtifacts(builtin);
}
#ifdef __cplusplus
}
#endif
