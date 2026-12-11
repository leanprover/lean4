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
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lake_ArtifactDescr_fromJson_x3f(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lake_lowerHexUInt64(uint64_t);
lean_object* l_Lean_Json_getObj_x3f(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(lean_object*);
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
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f(lean_object*);
static const lean_closure_object l_Lake_instFromJsonModuleOutputDescrs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_ModuleOutputDescrs_fromJson_x3f, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
if (lean_obj_tag(v_oleanServer_x3f_3_) == 0)
{
v_descrs_6_ = v_descrs_11_;
goto v___jp_5_;
}
else
{
lean_object* v_val_12_; lean_object* v_descrs_13_; 
v_val_12_ = lean_ctor_get(v_oleanServer_x3f_3_, 0);
lean_inc(v_val_12_);
lean_dec_ref_known(v_oleanServer_x3f_3_, 1);
v_descrs_13_ = lean_array_push(v_descrs_11_, v_val_12_);
v_descrs_6_ = v_descrs_13_;
goto v___jp_5_;
}
v___jp_5_:
{
if (lean_obj_tag(v_oleanPrivate_x3f_4_) == 0)
{
return v_descrs_6_;
}
else
{
lean_object* v_val_7_; lean_object* v_descrs_8_; 
v_val_7_ = lean_ctor_get(v_oleanPrivate_x3f_4_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v_oleanPrivate_x3f_4_, 1);
v_descrs_8_ = lean_array_push(v_descrs_6_, v_val_7_);
return v_descrs_8_;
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
lean_inc_ref(v___y_59_);
v___x_63_ = l_Lake_JsonObject_insertJson(v___y_60_, v___y_59_, v___x_62_);
v___x_64_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
return v___x_64_;
}
v___jp_72_:
{
if (lean_obj_tag(v_ltar_x3f_71_) == 0)
{
lean_object* v___x_74_; 
v___x_74_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_74_, 0, v_obj_73_);
return v___x_74_;
}
else
{
lean_object* v_val_75_; uint64_t v_hash_76_; lean_object* v_ext_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; uint8_t v___x_81_; 
v_val_75_ = lean_ctor_get(v_ltar_x3f_71_, 0);
lean_inc(v_val_75_);
lean_dec_ref_known(v_ltar_x3f_71_, 1);
v_hash_76_ = lean_ctor_get_uint64(v_val_75_, sizeof(void*)*1);
v_ext_77_ = lean_ctor_get(v_val_75_, 0);
lean_inc_ref(v_ext_77_);
lean_dec(v_val_75_);
v___x_78_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__0));
v___x_79_ = lean_string_utf8_byte_size(v_ext_77_);
v___x_80_ = lean_unsigned_to_nat(0u);
v___x_81_ = lean_nat_dec_eq(v___x_79_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_82_ = l_Lake_lowerHexUInt64(v_hash_76_);
v___x_83_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_ModuleOutputDescrs_toJson_spec__0_spec__0___closed__0));
v___x_84_ = lean_string_append(v___x_82_, v___x_83_);
v___x_85_ = lean_string_append(v___x_84_, v_ext_77_);
lean_dec_ref(v_ext_77_);
v___y_59_ = v___x_78_;
v___y_60_ = v_obj_73_;
v___y_61_ = v___x_85_;
goto v___jp_58_;
}
else
{
lean_object* v___x_86_; 
lean_dec_ref(v_ext_77_);
v___x_86_ = l_Lake_lowerHexUInt64(v_hash_76_);
v___y_59_ = v___x_78_;
v___y_60_ = v_obj_73_;
v___y_61_ = v___x_86_;
goto v___jp_58_;
}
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
if (lean_obj_tag(v_bc_x3f_70_) == 0)
{
v_obj_73_ = v_obj_94_;
goto v___jp_72_;
}
else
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
if (lean_obj_tag(v_c_x3f_69_) == 0)
{
v_obj_94_ = v_obj_114_;
goto v___jp_93_;
}
else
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
if (lean_obj_tag(v_ir_x3f_68_) == 0)
{
v_obj_114_ = v_obj_134_;
goto v___jp_113_;
}
else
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
}
v___jp_147_:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_151_, 0, v___y_150_);
lean_inc_ref(v___y_149_);
v___x_152_ = l_Lake_JsonObject_insertJson(v___y_148_, v___y_149_, v___x_151_);
v_obj_134_ = v___x_152_;
goto v___jp_133_;
}
v___jp_164_:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_166_, 0, v___y_165_);
v___x_167_ = l_Lake_JsonObject_insertJson(v_obj_162_, v___x_163_, v___x_166_);
if (lean_obj_tag(v_irSig_x3f_67_) == 0)
{
v_obj_134_ = v___x_167_;
goto v___jp_133_;
}
else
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
v___y_148_ = v___x_167_;
v___y_149_ = v___x_171_;
v___y_150_ = v___x_178_;
goto v___jp_147_;
}
else
{
lean_object* v___x_179_; 
lean_dec_ref(v_ext_170_);
v___x_179_ = l_Lake_lowerHexUInt64(v_hash_169_);
v___y_148_ = v___x_167_;
v___y_149_ = v___x_171_;
v___y_150_ = v___x_179_;
goto v___jp_147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(lean_object* v_x_192_){
_start:
{
lean_object* v_j_194_; 
if (lean_obj_tag(v_x_192_) == 0)
{
lean_object* v___x_213_; 
v___x_213_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1___closed__0));
return v___x_213_;
}
else
{
v_j_194_ = v_x_192_;
goto v___jp_193_;
}
v___jp_193_:
{
lean_object* v___x_195_; 
v___x_195_ = l_Lake_ArtifactDescr_fromJson_x3f(v_j_194_);
if (lean_obj_tag(v___x_195_) == 0)
{
lean_object* v_a_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_203_; 
v_a_196_ = lean_ctor_get(v___x_195_, 0);
v_isSharedCheck_203_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_203_ == 0)
{
v___x_198_ = v___x_195_;
v_isShared_199_ = v_isSharedCheck_203_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_a_196_);
lean_dec(v___x_195_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_203_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v___x_201_; 
if (v_isShared_199_ == 0)
{
v___x_201_ = v___x_198_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v_a_196_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
else
{
lean_object* v_a_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_212_; 
v_a_204_ = lean_ctor_get(v___x_195_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_212_ == 0)
{
v___x_206_ = v___x_195_;
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_a_204_);
lean_dec(v___x_195_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v___x_210_; 
v___x_208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_208_, 0, v_a_204_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v___x_208_);
v___x_210_ = v___x_206_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_208_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(lean_object* v_x_216_){
_start:
{
lean_object* v_j_218_; 
if (lean_obj_tag(v_x_216_) == 0)
{
lean_object* v___x_237_; 
v___x_237_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___closed__0));
return v___x_237_;
}
else
{
v_j_218_ = v_x_216_;
goto v___jp_217_;
}
v___jp_217_:
{
lean_object* v___x_219_; 
v___x_219_ = l_Lean_Json_getBool_x3f(v_j_218_);
if (lean_obj_tag(v___x_219_) == 0)
{
lean_object* v_a_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_227_; 
v_a_220_ = lean_ctor_get(v___x_219_, 0);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_219_);
if (v_isSharedCheck_227_ == 0)
{
v___x_222_ = v___x_219_;
v_isShared_223_ = v_isSharedCheck_227_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_a_220_);
lean_dec(v___x_219_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_227_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_225_; 
if (v_isShared_223_ == 0)
{
v___x_225_ = v___x_222_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v_a_220_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
}
else
{
lean_object* v_a_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_236_; 
v_a_228_ = lean_ctor_get(v___x_219_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_219_);
if (v_isSharedCheck_236_ == 0)
{
v___x_230_ = v___x_219_;
v_isShared_231_ = v_isSharedCheck_236_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_a_228_);
lean_dec(v___x_219_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_236_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_232_, 0, v_a_228_);
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 0, v___x_232_);
v___x_234_ = v___x_230_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_232_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2___boxed(lean_object* v_x_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(v_x_238_);
lean_dec(v_x_238_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(size_t v_sz_240_, size_t v_i_241_, lean_object* v_bs_242_){
_start:
{
uint8_t v___x_243_; 
v___x_243_ = lean_usize_dec_lt(v_i_241_, v_sz_240_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; 
v___x_244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_244_, 0, v_bs_242_);
return v___x_244_;
}
else
{
lean_object* v_v_245_; lean_object* v___x_246_; 
v_v_245_ = lean_array_uget_borrowed(v_bs_242_, v_i_241_);
lean_inc(v_v_245_);
v___x_246_ = l_Lake_ArtifactDescr_fromJson_x3f(v_v_245_);
if (lean_obj_tag(v___x_246_) == 0)
{
lean_object* v_a_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_254_; 
lean_dec_ref(v_bs_242_);
v_a_247_ = lean_ctor_get(v___x_246_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_246_);
if (v_isSharedCheck_254_ == 0)
{
v___x_249_ = v___x_246_;
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_a_247_);
lean_dec(v___x_246_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_252_; 
if (v_isShared_250_ == 0)
{
v___x_252_ = v___x_249_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_a_247_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
else
{
lean_object* v_a_255_; lean_object* v___x_256_; lean_object* v_bs_x27_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; 
v_a_255_ = lean_ctor_get(v___x_246_, 0);
lean_inc(v_a_255_);
lean_dec_ref_known(v___x_246_, 1);
v___x_256_ = lean_unsigned_to_nat(0u);
v_bs_x27_257_ = lean_array_uset(v_bs_242_, v_i_241_, v___x_256_);
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_i_241_, v___x_258_);
v___x_260_ = lean_array_uset(v_bs_x27_257_, v_i_241_, v_a_255_);
v_i_241_ = v___x_259_;
v_bs_242_ = v___x_260_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0___boxed(lean_object* v_sz_262_, lean_object* v_i_263_, lean_object* v_bs_264_){
_start:
{
size_t v_sz_boxed_265_; size_t v_i_boxed_266_; lean_object* v_res_267_; 
v_sz_boxed_265_ = lean_unbox_usize(v_sz_262_);
lean_dec(v_sz_262_);
v_i_boxed_266_ = lean_unbox_usize(v_i_263_);
lean_dec(v_i_263_);
v_res_267_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(v_sz_boxed_265_, v_i_boxed_266_, v_bs_264_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(lean_object* v_x_270_){
_start:
{
if (lean_obj_tag(v_x_270_) == 4)
{
lean_object* v_elems_271_; size_t v_sz_272_; size_t v___x_273_; lean_object* v___x_274_; 
v_elems_271_ = lean_ctor_get(v_x_270_, 0);
lean_inc_ref(v_elems_271_);
lean_dec_ref_known(v_x_270_, 1);
v_sz_272_ = lean_array_size(v_elems_271_);
v___x_273_ = ((size_t)0ULL);
v___x_274_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0_spec__0(v_sz_272_, v___x_273_, v_elems_271_);
return v___x_274_;
}
else
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_275_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__0));
v___x_276_ = lean_unsigned_to_nat(80u);
v___x_277_ = l_Lean_Json_pretty(v_x_270_, v___x_276_);
v___x_278_ = lean_string_append(v___x_275_, v___x_277_);
lean_dec_ref(v___x_277_);
v___x_279_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0___closed__1));
v___x_280_ = lean_string_append(v___x_278_, v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleOutputDescrs_fromJson_x3f(lean_object* v_val_299_){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = l_Lean_Json_getObj_x3f(v_val_299_);
if (lean_obj_tag(v___x_300_) == 0)
{
lean_object* v_a_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_308_; 
v_a_301_ = lean_ctor_get(v___x_300_, 0);
v_isSharedCheck_308_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_308_ == 0)
{
v___x_303_ = v___x_300_;
v_isShared_304_ = v_isSharedCheck_308_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_a_301_);
lean_dec(v___x_300_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_308_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v___x_306_; 
if (v_isShared_304_ == 0)
{
v___x_306_ = v___x_303_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_a_301_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
}
else
{
lean_object* v_a_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v_a_309_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_a_309_);
lean_dec_ref_known(v___x_300_, 1);
v___x_310_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__5));
v___x_311_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_310_);
if (lean_obj_tag(v___x_311_) == 0)
{
lean_object* v___x_312_; 
lean_dec(v_a_309_);
v___x_312_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__1));
return v___x_312_;
}
else
{
lean_object* v_val_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_529_; 
v_val_313_ = lean_ctor_get(v___x_311_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_311_);
if (v_isSharedCheck_529_ == 0)
{
v___x_315_ = v___x_311_;
v_isShared_316_ = v_isSharedCheck_529_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_val_313_);
lean_dec(v___x_311_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_529_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; 
v___x_317_ = l_Lean_Array_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__0(v_val_313_);
if (lean_obj_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_327_; 
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_318_ = lean_ctor_get(v___x_317_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_317_);
if (v_isSharedCheck_327_ == 0)
{
v___x_320_ = v___x_317_;
v_isShared_321_ = v_isSharedCheck_327_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_a_318_);
lean_dec(v___x_317_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_327_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_322_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__2));
v___x_323_ = lean_string_append(v___x_322_, v_a_318_);
lean_dec(v_a_318_);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 0, v___x_323_);
v___x_325_ = v___x_320_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_323_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
else
{
lean_object* v_a_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_528_; 
v_a_328_ = lean_ctor_get(v___x_317_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_317_);
if (v_isSharedCheck_528_ == 0)
{
v___x_330_ = v___x_317_;
v_isShared_331_ = v_isSharedCheck_528_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_a_328_);
lean_dec(v___x_317_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_528_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_array_get_size(v_a_328_);
v___x_334_ = lean_nat_dec_lt(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; 
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v___x_335_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__4));
return v___x_335_;
}
else
{
lean_object* v___x_336_; uint8_t v___y_338_; lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v___y_345_; lean_object* v___y_346_; uint8_t v___y_352_; lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v___y_359_; lean_object* v___y_368_; lean_object* v___y_369_; lean_object* v___y_370_; lean_object* v___y_371_; lean_object* v___y_372_; lean_object* v___y_373_; uint8_t v___y_374_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_386_; lean_object* v_a_387_; lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v_a_398_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v_a_420_; lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v_a_441_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v_a_461_; lean_object* v_a_479_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_336_ = lean_array_fget(v_a_328_, v___x_332_);
v___x_512_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__4));
v___x_513_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_512_);
if (lean_obj_tag(v___x_513_) == 0)
{
lean_object* v___x_514_; 
v___x_514_ = lean_box(0);
v_a_479_ = v___x_514_;
goto v___jp_478_;
}
else
{
lean_object* v_val_515_; lean_object* v___x_516_; 
v_val_515_ = lean_ctor_get(v___x_513_, 0);
lean_inc(v_val_515_);
lean_dec_ref_known(v___x_513_, 1);
v___x_516_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__2(v_val_515_);
lean_dec(v_val_515_);
if (lean_obj_tag(v___x_516_) == 0)
{
lean_object* v_a_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_526_; 
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_517_ = lean_ctor_get(v___x_516_, 0);
v_isSharedCheck_526_ = !lean_is_exclusive(v___x_516_);
if (v_isSharedCheck_526_ == 0)
{
v___x_519_ = v___x_516_;
v_isShared_520_ = v_isSharedCheck_526_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_a_517_);
lean_dec(v___x_516_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_526_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_521_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__13));
v___x_522_ = lean_string_append(v___x_521_, v_a_517_);
lean_dec(v_a_517_);
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 0, v___x_522_);
v___x_524_ = v___x_519_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_522_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
return v___x_524_;
}
}
}
else
{
lean_object* v_a_527_; 
v_a_527_ = lean_ctor_get(v___x_516_, 0);
lean_inc(v_a_527_);
lean_dec_ref_known(v___x_516_, 1);
v_a_479_ = v_a_527_;
goto v___jp_478_;
}
}
v___jp_337_:
{
lean_object* v___x_347_; lean_object* v___x_349_; 
v___x_347_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_347_, 0, v___x_336_);
lean_ctor_set(v___x_347_, 1, v___y_342_);
lean_ctor_set(v___x_347_, 2, v___y_346_);
lean_ctor_set(v___x_347_, 3, v___y_343_);
lean_ctor_set(v___x_347_, 4, v___y_345_);
lean_ctor_set(v___x_347_, 5, v___y_341_);
lean_ctor_set(v___x_347_, 6, v___y_344_);
lean_ctor_set(v___x_347_, 7, v___y_340_);
lean_ctor_set(v___x_347_, 8, v___y_339_);
lean_ctor_set_uint8(v___x_347_, sizeof(void*)*9, v___y_338_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 0, v___x_347_);
v___x_349_ = v___x_330_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_347_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
v___jp_351_:
{
lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_360_ = lean_unsigned_to_nat(2u);
v___x_361_ = lean_nat_dec_lt(v___x_360_, v___x_333_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; 
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
v___x_362_ = lean_box(0);
v___y_338_ = v___y_352_;
v___y_339_ = v___y_353_;
v___y_340_ = v___y_354_;
v___y_341_ = v___y_355_;
v___y_342_ = v___y_359_;
v___y_343_ = v___y_356_;
v___y_344_ = v___y_357_;
v___y_345_ = v___y_358_;
v___y_346_ = v___x_362_;
goto v___jp_337_;
}
else
{
lean_object* v___x_363_; lean_object* v___x_365_; 
v___x_363_ = lean_array_fget(v_a_328_, v___x_360_);
lean_dec(v_a_328_);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 0, v___x_363_);
v___x_365_ = v___x_315_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_363_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
v___y_338_ = v___y_352_;
v___y_339_ = v___y_353_;
v___y_340_ = v___y_354_;
v___y_341_ = v___y_355_;
v___y_342_ = v___y_359_;
v___y_343_ = v___y_356_;
v___y_344_ = v___y_357_;
v___y_345_ = v___y_358_;
v___y_346_ = v___x_365_;
goto v___jp_337_;
}
}
}
v___jp_367_:
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_dec_lt(v___x_375_, v___x_333_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; 
v___x_377_ = lean_box(0);
v___y_352_ = v___y_374_;
v___y_353_ = v___y_368_;
v___y_354_ = v___y_369_;
v___y_355_ = v___y_370_;
v___y_356_ = v___y_371_;
v___y_357_ = v___y_372_;
v___y_358_ = v___y_373_;
v___y_359_ = v___x_377_;
goto v___jp_351_;
}
else
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = lean_array_fget_borrowed(v_a_328_, v___x_375_);
lean_inc(v___x_378_);
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
v___y_352_ = v___y_374_;
v___y_353_ = v___y_368_;
v___y_354_ = v___y_369_;
v___y_355_ = v___y_370_;
v___y_356_ = v___y_371_;
v___y_357_ = v___y_372_;
v___y_358_ = v___y_373_;
v___y_359_ = v___x_379_;
goto v___jp_351_;
}
}
v___jp_380_:
{
if (lean_obj_tag(v___y_384_) == 0)
{
lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_388_ = lean_unsigned_to_nat(1u);
v___x_389_ = lean_nat_dec_lt(v___x_388_, v___x_333_);
v___y_368_ = v_a_387_;
v___y_369_ = v___y_381_;
v___y_370_ = v___y_382_;
v___y_371_ = v___y_383_;
v___y_372_ = v___y_385_;
v___y_373_ = v___y_386_;
v___y_374_ = v___x_389_;
goto v___jp_367_;
}
else
{
lean_object* v_val_390_; uint8_t v___x_391_; 
v_val_390_ = lean_ctor_get(v___y_384_, 0);
lean_inc(v_val_390_);
lean_dec_ref_known(v___y_384_, 1);
v___x_391_ = lean_unbox(v_val_390_);
lean_dec(v_val_390_);
v___y_368_ = v_a_387_;
v___y_369_ = v___y_381_;
v___y_370_ = v___y_382_;
v___y_371_ = v___y_383_;
v___y_372_ = v___y_385_;
v___y_373_ = v___y_386_;
v___y_374_ = v___x_391_;
goto v___jp_367_;
}
}
v___jp_392_:
{
lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_399_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__0));
v___x_400_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_399_);
lean_dec(v_a_309_);
if (lean_obj_tag(v___x_400_) == 0)
{
lean_object* v___x_401_; 
v___x_401_ = lean_box(0);
v___y_381_ = v_a_398_;
v___y_382_ = v___y_393_;
v___y_383_ = v___y_394_;
v___y_384_ = v___y_396_;
v___y_385_ = v___y_395_;
v___y_386_ = v___y_397_;
v_a_387_ = v___x_401_;
goto v___jp_380_;
}
else
{
lean_object* v_val_402_; lean_object* v___x_403_; 
v_val_402_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_val_402_);
lean_dec_ref_known(v___x_400_, 1);
v___x_403_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_402_);
if (lean_obj_tag(v___x_403_) == 0)
{
lean_object* v_a_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_413_; 
lean_dec(v_a_398_);
lean_dec(v___y_397_);
lean_dec(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v___y_393_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
v_a_404_ = lean_ctor_get(v___x_403_, 0);
v_isSharedCheck_413_ = !lean_is_exclusive(v___x_403_);
if (v_isSharedCheck_413_ == 0)
{
v___x_406_ = v___x_403_;
v_isShared_407_ = v_isSharedCheck_413_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_a_404_);
lean_dec(v___x_403_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_413_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_411_; 
v___x_408_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__5));
v___x_409_ = lean_string_append(v___x_408_, v_a_404_);
lean_dec(v_a_404_);
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 0, v___x_409_);
v___x_411_ = v___x_406_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_409_);
v___x_411_ = v_reuseFailAlloc_412_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
return v___x_411_;
}
}
}
else
{
lean_object* v_a_414_; 
v_a_414_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_a_414_);
lean_dec_ref_known(v___x_403_, 1);
v___y_381_ = v_a_398_;
v___y_382_ = v___y_393_;
v___y_383_ = v___y_394_;
v___y_384_ = v___y_396_;
v___y_385_ = v___y_395_;
v___y_386_ = v___y_397_;
v_a_387_ = v_a_414_;
goto v___jp_380_;
}
}
}
v___jp_415_:
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__1));
v___x_422_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_421_);
if (lean_obj_tag(v___x_422_) == 0)
{
lean_object* v___x_423_; 
v___x_423_ = lean_box(0);
v___y_393_ = v___y_416_;
v___y_394_ = v___y_417_;
v___y_395_ = v_a_420_;
v___y_396_ = v___y_418_;
v___y_397_ = v___y_419_;
v_a_398_ = v___x_423_;
goto v___jp_392_;
}
else
{
lean_object* v_val_424_; lean_object* v___x_425_; 
v_val_424_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_val_424_);
lean_dec_ref_known(v___x_422_, 1);
v___x_425_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_424_);
if (lean_obj_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_435_; 
lean_dec(v_a_420_);
lean_dec(v___y_419_);
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec(v___y_416_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_435_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_435_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_435_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_430_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__6));
v___x_431_ = lean_string_append(v___x_430_, v_a_426_);
lean_dec(v_a_426_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 0, v___x_431_);
v___x_433_ = v___x_428_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_431_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
else
{
lean_object* v_a_436_; 
v_a_436_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_436_);
lean_dec_ref_known(v___x_425_, 1);
v___y_393_ = v___y_416_;
v___y_394_ = v___y_417_;
v___y_395_ = v_a_420_;
v___y_396_ = v___y_418_;
v___y_397_ = v___y_419_;
v_a_398_ = v_a_436_;
goto v___jp_392_;
}
}
}
v___jp_437_:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__2));
v___x_443_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_442_);
if (lean_obj_tag(v___x_443_) == 0)
{
lean_object* v___x_444_; 
v___x_444_ = lean_box(0);
v___y_416_ = v_a_441_;
v___y_417_ = v___y_438_;
v___y_418_ = v___y_439_;
v___y_419_ = v___y_440_;
v_a_420_ = v___x_444_;
goto v___jp_415_;
}
else
{
lean_object* v_val_445_; lean_object* v___x_446_; 
v_val_445_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___x_443_, 1);
v___x_446_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_445_);
if (lean_obj_tag(v___x_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_456_; 
lean_dec(v_a_441_);
lean_dec(v___y_440_);
lean_dec(v___y_439_);
lean_dec_ref(v___y_438_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_456_ == 0)
{
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_456_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_456_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_454_; 
v___x_451_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__7));
v___x_452_ = lean_string_append(v___x_451_, v_a_447_);
lean_dec(v_a_447_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_452_);
v___x_454_ = v___x_449_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_452_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
else
{
lean_object* v_a_457_; 
v_a_457_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v___x_446_, 1);
v___y_416_ = v_a_441_;
v___y_417_ = v___y_438_;
v___y_418_ = v___y_439_;
v___y_419_ = v___y_440_;
v_a_420_ = v_a_457_;
goto v___jp_415_;
}
}
}
v___jp_458_:
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__3));
v___x_463_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_462_);
if (lean_obj_tag(v___x_463_) == 0)
{
lean_object* v___x_464_; 
v___x_464_ = lean_box(0);
v___y_438_ = v___y_459_;
v___y_439_ = v___y_460_;
v___y_440_ = v_a_461_;
v_a_441_ = v___x_464_;
goto v___jp_437_;
}
else
{
lean_object* v_val_465_; lean_object* v___x_466_; 
v_val_465_ = lean_ctor_get(v___x_463_, 0);
lean_inc(v_val_465_);
lean_dec_ref_known(v___x_463_, 1);
v___x_466_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_465_);
if (lean_obj_tag(v___x_466_) == 0)
{
lean_object* v_a_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_476_; 
lean_dec(v_a_461_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_467_ = lean_ctor_get(v___x_466_, 0);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_476_ == 0)
{
v___x_469_ = v___x_466_;
v_isShared_470_ = v_isSharedCheck_476_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_a_467_);
lean_dec(v___x_466_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_476_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_474_; 
v___x_471_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__8));
v___x_472_ = lean_string_append(v___x_471_, v_a_467_);
lean_dec(v_a_467_);
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 0, v___x_472_);
v___x_474_ = v___x_469_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v___x_472_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
else
{
lean_object* v_a_477_; 
v_a_477_ = lean_ctor_get(v___x_466_, 0);
lean_inc(v_a_477_);
lean_dec_ref_known(v___x_466_, 1);
v___y_438_ = v___y_459_;
v___y_439_ = v___y_460_;
v___y_440_ = v_a_461_;
v_a_441_ = v_a_477_;
goto v___jp_437_;
}
}
}
v___jp_478_:
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__6));
v___x_481_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_480_);
if (lean_obj_tag(v___x_481_) == 0)
{
lean_object* v___x_482_; 
lean_dec(v_a_479_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v___x_482_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__10));
return v___x_482_;
}
else
{
lean_object* v_val_483_; lean_object* v___x_484_; 
v_val_483_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_val_483_);
lean_dec_ref_known(v___x_481_, 1);
v___x_484_ = l_Lake_ArtifactDescr_fromJson_x3f(v_val_483_);
if (lean_obj_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_494_; 
lean_dec(v_a_479_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_485_ = lean_ctor_get(v___x_484_, 0);
v_isSharedCheck_494_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_494_ == 0)
{
v___x_487_ = v___x_484_;
v_isShared_488_ = v_isSharedCheck_494_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_dec(v___x_484_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_494_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_492_; 
v___x_489_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__11));
v___x_490_ = lean_string_append(v___x_489_, v_a_485_);
lean_dec(v_a_485_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_490_);
v___x_492_ = v___x_487_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_490_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
return v___x_492_;
}
}
}
else
{
lean_object* v_a_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v_a_495_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_a_495_);
lean_dec_ref_known(v___x_484_, 1);
v___x_496_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_toJson___closed__7));
v___x_497_ = l_Lake_JsonObject_getJson_x3f(v_a_309_, v___x_496_);
if (lean_obj_tag(v___x_497_) == 0)
{
lean_object* v___x_498_; 
v___x_498_ = lean_box(0);
v___y_459_ = v_a_495_;
v___y_460_ = v_a_479_;
v_a_461_ = v___x_498_;
goto v___jp_458_;
}
else
{
lean_object* v_val_499_; lean_object* v___x_500_; 
v_val_499_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_val_499_);
lean_dec_ref_known(v___x_497_, 1);
v___x_500_ = l_Lean_Option_fromJson_x3f___at___00Lake_ModuleOutputDescrs_fromJson_x3f_spec__1(v_val_499_);
if (lean_obj_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_510_; 
lean_dec(v_a_495_);
lean_dec(v_a_479_);
lean_dec(v___x_336_);
lean_del_object(v___x_330_);
lean_dec(v_a_328_);
lean_del_object(v___x_315_);
lean_dec(v_a_309_);
v_a_501_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_510_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_510_ == 0)
{
v___x_503_ = v___x_500_;
v_isShared_504_ = v_isSharedCheck_510_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_500_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_510_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_508_; 
v___x_505_ = ((lean_object*)(l_Lake_ModuleOutputDescrs_fromJson_x3f___closed__12));
v___x_506_ = lean_string_append(v___x_505_, v_a_501_);
lean_dec(v_a_501_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_506_);
v___x_508_ = v___x_503_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v___x_506_);
v___x_508_ = v_reuseFailAlloc_509_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
return v___x_508_;
}
}
}
else
{
lean_object* v_a_511_; 
v_a_511_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_a_511_);
lean_dec_ref_known(v___x_500_, 1);
v___y_459_ = v_a_495_;
v___y_460_ = v_a_479_;
v_a_461_ = v_a_511_;
goto v___jp_458_;
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleOutputArtifacts_descrs(lean_object* v_arts_532_){
_start:
{
lean_object* v_olean_533_; uint8_t v_isModule_534_; lean_object* v_oleanServer_x3f_535_; lean_object* v_oleanPrivate_x3f_536_; lean_object* v_ilean_537_; lean_object* v_irSig_x3f_538_; lean_object* v_ir_x3f_539_; lean_object* v_c_x3f_540_; lean_object* v_bc_x3f_541_; lean_object* v_ltar_x3f_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_656_; 
v_olean_533_ = lean_ctor_get(v_arts_532_, 0);
v_isModule_534_ = lean_ctor_get_uint8(v_arts_532_, sizeof(void*)*9);
v_oleanServer_x3f_535_ = lean_ctor_get(v_arts_532_, 1);
v_oleanPrivate_x3f_536_ = lean_ctor_get(v_arts_532_, 2);
v_ilean_537_ = lean_ctor_get(v_arts_532_, 3);
v_irSig_x3f_538_ = lean_ctor_get(v_arts_532_, 4);
v_ir_x3f_539_ = lean_ctor_get(v_arts_532_, 5);
v_c_x3f_540_ = lean_ctor_get(v_arts_532_, 6);
v_bc_x3f_541_ = lean_ctor_get(v_arts_532_, 7);
v_ltar_x3f_542_ = lean_ctor_get(v_arts_532_, 8);
v_isSharedCheck_656_ = !lean_is_exclusive(v_arts_532_);
if (v_isSharedCheck_656_ == 0)
{
v___x_544_ = v_arts_532_;
v_isShared_545_ = v_isSharedCheck_656_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_ltar_x3f_542_);
lean_inc(v_bc_x3f_541_);
lean_inc(v_c_x3f_540_);
lean_inc(v_ir_x3f_539_);
lean_inc(v_irSig_x3f_538_);
lean_inc(v_ilean_537_);
lean_inc(v_oleanPrivate_x3f_536_);
lean_inc(v_oleanServer_x3f_535_);
lean_inc(v_olean_533_);
lean_dec(v_arts_532_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_656_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v_descr_546_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_605_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v___y_608_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_635_; 
v_descr_546_ = lean_ctor_get(v_olean_533_, 0);
lean_inc_ref(v_descr_546_);
lean_dec_ref(v_olean_533_);
if (lean_obj_tag(v_oleanServer_x3f_535_) == 0)
{
lean_object* v___x_646_; 
v___x_646_ = lean_box(0);
v___y_635_ = v___x_646_;
goto v___jp_634_;
}
else
{
lean_object* v_val_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_655_; 
v_val_647_ = lean_ctor_get(v_oleanServer_x3f_535_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v_oleanServer_x3f_535_);
if (v_isSharedCheck_655_ == 0)
{
v___x_649_ = v_oleanServer_x3f_535_;
v_isShared_650_ = v_isSharedCheck_655_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_val_647_);
lean_dec(v_oleanServer_x3f_535_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_655_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v_descr_651_; lean_object* v___x_653_; 
v_descr_651_ = lean_ctor_get(v_val_647_, 0);
lean_inc_ref(v_descr_651_);
lean_dec(v_val_647_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v_descr_651_);
v___x_653_ = v___x_649_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_descr_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
v___y_635_ = v___x_653_;
goto v___jp_634_;
}
}
}
v___jp_547_:
{
if (lean_obj_tag(v_ltar_x3f_542_) == 0)
{
lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_555_ = lean_box(0);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 8, v___x_555_);
lean_ctor_set(v___x_544_, 7, v___y_554_);
lean_ctor_set(v___x_544_, 6, v___y_550_);
lean_ctor_set(v___x_544_, 5, v___y_551_);
lean_ctor_set(v___x_544_, 4, v___y_548_);
lean_ctor_set(v___x_544_, 3, v___y_553_);
lean_ctor_set(v___x_544_, 2, v___y_549_);
lean_ctor_set(v___x_544_, 1, v___y_552_);
lean_ctor_set(v___x_544_, 0, v_descr_546_);
v___x_557_ = v___x_544_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_descr_546_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v___y_552_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v___y_549_);
lean_ctor_set(v_reuseFailAlloc_558_, 3, v___y_553_);
lean_ctor_set(v_reuseFailAlloc_558_, 4, v___y_548_);
lean_ctor_set(v_reuseFailAlloc_558_, 5, v___y_551_);
lean_ctor_set(v_reuseFailAlloc_558_, 6, v___y_550_);
lean_ctor_set(v_reuseFailAlloc_558_, 7, v___y_554_);
lean_ctor_set(v_reuseFailAlloc_558_, 8, v___x_555_);
lean_ctor_set_uint8(v_reuseFailAlloc_558_, sizeof(void*)*9, v_isModule_534_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
else
{
lean_object* v_val_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_570_; 
v_val_559_ = lean_ctor_get(v_ltar_x3f_542_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v_ltar_x3f_542_);
if (v_isSharedCheck_570_ == 0)
{
v___x_561_ = v_ltar_x3f_542_;
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_val_559_);
lean_dec(v_ltar_x3f_542_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v_descr_563_; lean_object* v___x_565_; 
v_descr_563_ = lean_ctor_get(v_val_559_, 0);
lean_inc_ref(v_descr_563_);
lean_dec(v_val_559_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v_descr_563_);
v___x_565_ = v___x_561_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_descr_563_);
v___x_565_ = v_reuseFailAlloc_569_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_567_; 
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 8, v___x_565_);
lean_ctor_set(v___x_544_, 7, v___y_554_);
lean_ctor_set(v___x_544_, 6, v___y_550_);
lean_ctor_set(v___x_544_, 5, v___y_551_);
lean_ctor_set(v___x_544_, 4, v___y_548_);
lean_ctor_set(v___x_544_, 3, v___y_553_);
lean_ctor_set(v___x_544_, 2, v___y_549_);
lean_ctor_set(v___x_544_, 1, v___y_552_);
lean_ctor_set(v___x_544_, 0, v_descr_546_);
v___x_567_ = v___x_544_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_descr_546_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___y_552_);
lean_ctor_set(v_reuseFailAlloc_568_, 2, v___y_549_);
lean_ctor_set(v_reuseFailAlloc_568_, 3, v___y_553_);
lean_ctor_set(v_reuseFailAlloc_568_, 4, v___y_548_);
lean_ctor_set(v_reuseFailAlloc_568_, 5, v___y_551_);
lean_ctor_set(v_reuseFailAlloc_568_, 6, v___y_550_);
lean_ctor_set(v_reuseFailAlloc_568_, 7, v___y_554_);
lean_ctor_set(v_reuseFailAlloc_568_, 8, v___x_565_);
lean_ctor_set_uint8(v_reuseFailAlloc_568_, sizeof(void*)*9, v_isModule_534_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
}
}
}
v___jp_571_:
{
if (lean_obj_tag(v_bc_x3f_541_) == 0)
{
lean_object* v___x_578_; 
v___x_578_ = lean_box(0);
v___y_548_ = v___y_572_;
v___y_549_ = v___y_573_;
v___y_550_ = v___y_577_;
v___y_551_ = v___y_575_;
v___y_552_ = v___y_574_;
v___y_553_ = v___y_576_;
v___y_554_ = v___x_578_;
goto v___jp_547_;
}
else
{
lean_object* v_val_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_587_; 
v_val_579_ = lean_ctor_get(v_bc_x3f_541_, 0);
v_isSharedCheck_587_ = !lean_is_exclusive(v_bc_x3f_541_);
if (v_isSharedCheck_587_ == 0)
{
v___x_581_ = v_bc_x3f_541_;
v_isShared_582_ = v_isSharedCheck_587_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_val_579_);
lean_dec(v_bc_x3f_541_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_587_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v_descr_583_; lean_object* v___x_585_; 
v_descr_583_ = lean_ctor_get(v_val_579_, 0);
lean_inc_ref(v_descr_583_);
lean_dec(v_val_579_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v_descr_583_);
v___x_585_ = v___x_581_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_descr_583_);
v___x_585_ = v_reuseFailAlloc_586_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
v___y_548_ = v___y_572_;
v___y_549_ = v___y_573_;
v___y_550_ = v___y_577_;
v___y_551_ = v___y_575_;
v___y_552_ = v___y_574_;
v___y_553_ = v___y_576_;
v___y_554_ = v___x_585_;
goto v___jp_547_;
}
}
}
}
v___jp_588_:
{
if (lean_obj_tag(v_c_x3f_540_) == 0)
{
lean_object* v___x_594_; 
v___x_594_ = lean_box(0);
v___y_572_ = v___y_589_;
v___y_573_ = v___y_590_;
v___y_574_ = v___y_591_;
v___y_575_ = v___y_593_;
v___y_576_ = v___y_592_;
v___y_577_ = v___x_594_;
goto v___jp_571_;
}
else
{
lean_object* v_val_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_603_; 
v_val_595_ = lean_ctor_get(v_c_x3f_540_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v_c_x3f_540_);
if (v_isSharedCheck_603_ == 0)
{
v___x_597_ = v_c_x3f_540_;
v_isShared_598_ = v_isSharedCheck_603_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_val_595_);
lean_dec(v_c_x3f_540_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_603_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v_descr_599_; lean_object* v___x_601_; 
v_descr_599_ = lean_ctor_get(v_val_595_, 0);
lean_inc_ref(v_descr_599_);
lean_dec(v_val_595_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 0, v_descr_599_);
v___x_601_ = v___x_597_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_descr_599_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
v___y_572_ = v___y_589_;
v___y_573_ = v___y_590_;
v___y_574_ = v___y_591_;
v___y_575_ = v___y_593_;
v___y_576_ = v___y_592_;
v___y_577_ = v___x_601_;
goto v___jp_571_;
}
}
}
}
v___jp_604_:
{
if (lean_obj_tag(v_ir_x3f_539_) == 0)
{
lean_object* v___x_609_; 
v___x_609_ = lean_box(0);
v___y_589_ = v___y_608_;
v___y_590_ = v___y_605_;
v___y_591_ = v___y_606_;
v___y_592_ = v___y_607_;
v___y_593_ = v___x_609_;
goto v___jp_588_;
}
else
{
lean_object* v_val_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_618_; 
v_val_610_ = lean_ctor_get(v_ir_x3f_539_, 0);
v_isSharedCheck_618_ = !lean_is_exclusive(v_ir_x3f_539_);
if (v_isSharedCheck_618_ == 0)
{
v___x_612_ = v_ir_x3f_539_;
v_isShared_613_ = v_isSharedCheck_618_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_val_610_);
lean_dec(v_ir_x3f_539_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_618_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v_descr_614_; lean_object* v___x_616_; 
v_descr_614_ = lean_ctor_get(v_val_610_, 0);
lean_inc_ref(v_descr_614_);
lean_dec(v_val_610_);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 0, v_descr_614_);
v___x_616_ = v___x_612_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_descr_614_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
v___y_589_ = v___y_608_;
v___y_590_ = v___y_605_;
v___y_591_ = v___y_606_;
v___y_592_ = v___y_607_;
v___y_593_ = v___x_616_;
goto v___jp_588_;
}
}
}
}
v___jp_619_:
{
if (lean_obj_tag(v_irSig_x3f_538_) == 0)
{
lean_object* v_descr_622_; lean_object* v___x_623_; 
v_descr_622_ = lean_ctor_get(v_ilean_537_, 0);
lean_inc_ref(v_descr_622_);
lean_dec_ref(v_ilean_537_);
v___x_623_ = lean_box(0);
v___y_605_ = v___y_621_;
v___y_606_ = v___y_620_;
v___y_607_ = v_descr_622_;
v___y_608_ = v___x_623_;
goto v___jp_604_;
}
else
{
lean_object* v_val_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_633_; 
v_val_624_ = lean_ctor_get(v_irSig_x3f_538_, 0);
v_isSharedCheck_633_ = !lean_is_exclusive(v_irSig_x3f_538_);
if (v_isSharedCheck_633_ == 0)
{
v___x_626_ = v_irSig_x3f_538_;
v_isShared_627_ = v_isSharedCheck_633_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_val_624_);
lean_dec(v_irSig_x3f_538_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_633_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v_descr_628_; lean_object* v_descr_629_; lean_object* v___x_631_; 
v_descr_628_ = lean_ctor_get(v_ilean_537_, 0);
lean_inc_ref(v_descr_628_);
lean_dec_ref(v_ilean_537_);
v_descr_629_ = lean_ctor_get(v_val_624_, 0);
lean_inc_ref(v_descr_629_);
lean_dec(v_val_624_);
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 0, v_descr_629_);
v___x_631_ = v___x_626_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_descr_629_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
v___y_605_ = v___y_621_;
v___y_606_ = v___y_620_;
v___y_607_ = v_descr_628_;
v___y_608_ = v___x_631_;
goto v___jp_604_;
}
}
}
}
v___jp_634_:
{
if (lean_obj_tag(v_oleanPrivate_x3f_536_) == 0)
{
lean_object* v___x_636_; 
v___x_636_ = lean_box(0);
v___y_620_ = v___y_635_;
v___y_621_ = v___x_636_;
goto v___jp_619_;
}
else
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_645_; 
v_val_637_ = lean_ctor_get(v_oleanPrivate_x3f_536_, 0);
v_isSharedCheck_645_ = !lean_is_exclusive(v_oleanPrivate_x3f_536_);
if (v_isSharedCheck_645_ == 0)
{
v___x_639_ = v_oleanPrivate_x3f_536_;
v_isShared_640_ = v_isSharedCheck_645_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v_oleanPrivate_x3f_536_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_645_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v_descr_641_; lean_object* v___x_643_; 
v_descr_641_ = lean_ctor_get(v_val_637_, 0);
lean_inc_ref(v_descr_641_);
lean_dec(v_val_637_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v_descr_641_);
v___x_643_ = v___x_639_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_descr_641_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
v___y_620_ = v___y_635_;
v___y_621_ = v___x_643_;
goto v___jp_619_;
}
}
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
