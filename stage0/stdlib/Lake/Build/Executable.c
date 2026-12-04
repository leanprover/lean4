// Lean compiler output
// Module: Lake.Build.Executable
// Imports: public import Lake.Config.FacetConfig import Lake.Build.Job.Register import Lake.Build.Target.Fetch import Lake.Build.Common import Lake.Build.Infos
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
lean_object* l_Lake_LeanExe_exeOnlyLinkArgs(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lake_BuildTrace_mix(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
extern lean_object* l_System_FilePath_exeExtension;
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
extern uint8_t l_System_Platform_isWindows;
uint8_t lean_strict_and(uint8_t, uint8_t);
lean_object* l_Lake_buildLeanExeSync(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern uint64_t l_Lake_Hash_nil;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
extern lean_object* l_Lake_LeanExe_exeFacet;
extern lean_object* l_Lake_LeanExe_keyword;
lean_object* l_Lake_mkRelPathString(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
extern lean_object* l_Lake_instDataKindFilePath;
extern lean_object* l_Lake_LeanExe_defaultFacet;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lake_Job_mapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lake_LeanExeConfig_toLeanLibConfig___redArg(lean_object*);
extern lean_object* l_Lake_Module_linkInfoNoExportFacet;
extern lean_object* l_Lake_Module_keyword;
extern lean_object* l_Lake_Module_linkInfoExportFacet;
lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__1(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___boxed(lean_object*);
static const lean_string_object l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "LeanExe.exeOnlyLinkArgs: "};
static const lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__0_value;
static const lean_string_object l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__1 = (const lean_object*)&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__2;
static lean_once_cell_t l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__0 = (const lean_object*)&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__1;
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ":exe"};
static const lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___closed__0 = (const lean_object*)&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanExe_exeFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanExe_exeFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanExe_exeFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_LeanExe_exeFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanExe_exeFacetConfig___closed__1 = (const lean_object*)&l_Lake_LeanExe_exeFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_LeanExe_exeFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanExe_exeFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_LeanExe_exeFacetConfig;
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanExe_defaultFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanExe_defaultFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanExe_defaultFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_LeanExe_defaultFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanExe_defaultFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanExe_defaultFacetConfig;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_LeanExe_initFacetConfigs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanExe_initFacetConfigs___closed__0;
static lean_once_cell_t l_Lake_LeanExe_initFacetConfigs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanExe_initFacetConfigs___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanExe_initFacetConfigs;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__1(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, uint64_t v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; uint64_t v___x_7_; uint64_t v___x_8_; uint64_t v___x_9_; uint64_t v___x_10_; size_t v___x_11_; size_t v___x_12_; 
v___x_6_ = lean_array_uget_borrowed(v_as_1_, v_i_2_);
v___x_7_ = l_Lake_Hash_nil;
v___x_8_ = lean_string_hash(v___x_6_);
v___x_9_ = lean_uint64_mix_hash(v___x_7_, v___x_8_);
v___x_10_ = lean_uint64_mix_hash(v_b_4_, v___x_9_);
v___x_11_ = ((size_t)1ULL);
v___x_12_ = lean_usize_add(v_i_2_, v___x_11_);
v_i_2_ = v___x_12_;
v_b_4_ = v___x_10_;
goto _start;
}
else
{
return v_b_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__1___boxed(lean_object* v_as_14_, lean_object* v_i_15_, lean_object* v_stop_16_, lean_object* v_b_17_){
_start:
{
size_t v_i_boxed_18_; size_t v_stop_boxed_19_; uint64_t v_b_boxed_20_; uint64_t v_res_21_; lean_object* v_r_22_; 
v_i_boxed_18_ = lean_unbox_usize(v_i_15_);
lean_dec(v_i_15_);
v_stop_boxed_19_ = lean_unbox_usize(v_stop_16_);
lean_dec(v_stop_16_);
v_b_boxed_20_ = lean_unbox_uint64(v_b_17_);
lean_dec_ref(v_b_17_);
v_res_21_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__1(v_as_14_, v_i_boxed_18_, v_stop_boxed_19_, v_b_boxed_20_);
lean_dec_ref(v_as_14_);
v_r_22_ = lean_box_uint64(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0(lean_object* v_x_24_, lean_object* v_x_25_){
_start:
{
if (lean_obj_tag(v_x_25_) == 0)
{
return v_x_24_;
}
else
{
lean_object* v_head_26_; lean_object* v_tail_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v_head_26_ = lean_ctor_get(v_x_25_, 0);
v_tail_27_ = lean_ctor_get(v_x_25_, 1);
v___x_28_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0___closed__0));
v___x_29_ = lean_string_append(v_x_24_, v___x_28_);
v___x_30_ = lean_string_append(v___x_29_, v_head_26_);
v_x_24_ = v___x_30_;
v_x_25_ = v_tail_27_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0___boxed(lean_object* v_x_32_, lean_object* v_x_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0(v_x_32_, v_x_33_);
lean_dec(v_x_33_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0(lean_object* v_x_38_){
_start:
{
if (lean_obj_tag(v_x_38_) == 0)
{
lean_object* v___x_39_; 
v___x_39_ = ((lean_object*)(l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__0));
return v___x_39_;
}
else
{
lean_object* v_tail_40_; 
v_tail_40_ = lean_ctor_get(v_x_38_, 1);
if (lean_obj_tag(v_tail_40_) == 0)
{
lean_object* v_head_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v_head_41_ = lean_ctor_get(v_x_38_, 0);
v___x_42_ = ((lean_object*)(l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__1));
v___x_43_ = lean_string_append(v___x_42_, v_head_41_);
v___x_44_ = ((lean_object*)(l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__2));
v___x_45_ = lean_string_append(v___x_43_, v___x_44_);
return v___x_45_;
}
else
{
lean_object* v_head_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; uint32_t v___x_50_; lean_object* v___x_51_; 
v_head_46_ = lean_ctor_get(v_x_38_, 0);
v___x_47_ = ((lean_object*)(l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___closed__1));
v___x_48_ = lean_string_append(v___x_47_, v_head_46_);
v___x_49_ = l_List_foldl___at___00List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0_spec__0(v___x_48_, v_tail_40_);
v___x_50_ = 93;
v___x_51_ = lean_string_push(v___x_49_, v___x_50_);
return v___x_51_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0___boxed(lean_object* v_x_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0(v_x_52_);
lean_dec(v_x_52_);
return v_res_53_;
}
}
static lean_object* _init_l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__2(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_unsigned_to_nat(0u);
v___x_57_ = lean_nat_to_int(v___x_56_);
return v___x_57_;
}
}
static lean_object* _init_l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__3(void){
_start:
{
uint32_t v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_58_ = 0;
v___x_59_ = lean_obj_once(&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__2, &l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__2_once, _init_l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__2);
v___x_60_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_60_, 0, v___x_59_);
lean_ctor_set_uint32(v___x_60_, sizeof(void*)*1, v___x_58_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0(lean_object* v_self_61_, lean_object* v_pkg_62_, lean_object* v_exeName_63_, uint8_t v_supportInterpreter_64_, lean_object* v_info_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_args_73_; lean_object* v_objs_74_; lean_object* v_libs_75_; lean_object* v___x_76_; lean_object* v_args_77_; uint64_t v___y_79_; uint64_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_args_73_ = lean_ctor_get(v_info_65_, 0);
lean_inc_ref(v_args_73_);
v_objs_74_ = lean_ctor_get(v_info_65_, 1);
lean_inc_ref(v_objs_74_);
v_libs_75_ = lean_ctor_get(v_info_65_, 2);
lean_inc_ref(v_libs_75_);
lean_dec_ref(v_info_65_);
v___x_76_ = l_Lake_LeanExe_exeOnlyLinkArgs(v_self_61_);
lean_inc_ref(v___x_76_);
v_args_77_ = l_Array_append___redArg(v___x_76_, v_args_73_);
lean_dec_ref(v_args_73_);
v___x_118_ = l_Lake_Hash_nil;
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_array_get_size(v___x_76_);
v___x_121_ = lean_nat_dec_lt(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
v___y_79_ = v___x_118_;
goto v___jp_78_;
}
else
{
size_t v___x_122_; size_t v___x_123_; uint64_t v___x_124_; 
v___x_122_ = ((size_t)0ULL);
v___x_123_ = lean_usize_of_nat(v___x_120_);
v___x_124_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__1(v___x_76_, v___x_122_, v___x_123_, v___x_118_);
v___y_79_ = v___x_124_;
goto v___jp_78_;
}
v___jp_78_:
{
lean_object* v_config_80_; lean_object* v_log_81_; uint8_t v_action_82_; uint8_t v_wantsRebuild_83_; uint8_t v_canceled_84_; lean_object* v_trace_85_; lean_object* v_buildTime_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_117_; 
v_config_80_ = lean_ctor_get(v_pkg_62_, 6);
lean_inc_ref(v_config_80_);
v_log_81_ = lean_ctor_get(v___y_71_, 0);
v_action_82_ = lean_ctor_get_uint8(v___y_71_, sizeof(void*)*3);
v_wantsRebuild_83_ = lean_ctor_get_uint8(v___y_71_, sizeof(void*)*3 + 1);
v_canceled_84_ = lean_ctor_get_uint8(v___y_71_, sizeof(void*)*3 + 2);
v_trace_85_ = lean_ctor_get(v___y_71_, 1);
v_buildTime_86_ = lean_ctor_get(v___y_71_, 2);
v_isSharedCheck_117_ = !lean_is_exclusive(v___y_71_);
if (v_isSharedCheck_117_ == 0)
{
v___x_88_ = v___y_71_;
v_isShared_89_ = v_isSharedCheck_117_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_buildTime_86_);
lean_inc(v_trace_85_);
lean_inc(v_log_81_);
lean_dec(v___y_71_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_117_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v_dir_90_; lean_object* v_buildDir_91_; lean_object* v_binDir_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v_dir_90_ = lean_ctor_get(v_pkg_62_, 4);
lean_inc_ref(v_dir_90_);
lean_dec_ref(v_pkg_62_);
v_buildDir_91_ = lean_ctor_get(v_config_80_, 5);
lean_inc_ref(v_buildDir_91_);
v_binDir_92_ = lean_ctor_get(v_config_80_, 8);
lean_inc_ref(v_binDir_92_);
lean_dec_ref(v_config_80_);
v___x_93_ = ((lean_object*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__0));
v___x_94_ = ((lean_object*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__1));
v___x_95_ = lean_array_to_list(v___x_76_);
v___x_96_ = l_List_toString___at___00__private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe_spec__0(v___x_95_);
lean_dec(v___x_95_);
v___x_97_ = lean_string_append(v___x_94_, v___x_96_);
lean_dec_ref(v___x_96_);
v___x_98_ = lean_string_append(v___x_93_, v___x_97_);
lean_dec_ref(v___x_97_);
v___x_99_ = lean_box(0);
v___x_100_ = lean_obj_once(&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__3, &l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__3_once, _init_l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___closed__3);
v___x_101_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_101_, 0, v___x_98_);
lean_ctor_set(v___x_101_, 1, v___x_99_);
lean_ctor_set(v___x_101_, 2, v___x_100_);
lean_ctor_set_uint64(v___x_101_, sizeof(void*)*3, v___y_79_);
v___x_102_ = l_Lake_BuildTrace_mix(v_trace_85_, v___x_101_);
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 1, v___x_102_);
v___x_104_ = v___x_88_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_log_81_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_116_, 2, v_buildTime_86_);
lean_ctor_set_uint8(v_reuseFailAlloc_116_, sizeof(void*)*3, v_action_82_);
lean_ctor_set_uint8(v_reuseFailAlloc_116_, sizeof(void*)*3 + 1, v_wantsRebuild_83_);
lean_ctor_set_uint8(v_reuseFailAlloc_116_, sizeof(void*)*3 + 2, v_canceled_84_);
v___x_104_ = v_reuseFailAlloc_116_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_105_ = l_System_FilePath_normalize(v_buildDir_91_);
v___x_106_ = l_Lake_joinRelative(v_dir_90_, v___x_105_);
v___x_107_ = l_System_FilePath_normalize(v_binDir_92_);
v___x_108_ = l_Lake_joinRelative(v___x_106_, v___x_107_);
v___x_109_ = l_System_FilePath_exeExtension;
v___x_110_ = l_System_FilePath_addExtension(v_exeName_63_, v___x_109_);
v___x_111_ = l_Lake_joinRelative(v___x_108_, v___x_110_);
v___x_112_ = l_System_Platform_isWindows;
v___x_113_ = lean_strict_and(v___x_112_, v_supportInterpreter_64_);
v___x_114_ = lean_box(0);
v___x_115_ = l_Lake_buildLeanExeSync(v___x_111_, v_objs_74_, v_libs_75_, v_args_77_, v___x_113_, v___x_114_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___x_104_);
return v___x_115_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___boxed(lean_object* v_self_125_, lean_object* v_pkg_126_, lean_object* v_exeName_127_, lean_object* v_supportInterpreter_128_, lean_object* v_info_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
uint8_t v_supportInterpreter_boxed_137_; lean_object* v_res_138_; 
v_supportInterpreter_boxed_137_ = lean_unbox(v_supportInterpreter_128_);
v_res_138_ = l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0(v_self_125_, v_pkg_126_, v_exeName_127_, v_supportInterpreter_boxed_137_, v_info_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v_self_125_);
return v_res_138_;
}
}
static lean_object* _init_l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__1(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = ((lean_object*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__0));
v___x_141_ = l_Lake_BuildTrace_nil(v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1(lean_object* v___x_142_, lean_object* v___f_143_, lean_object* v_infoJob_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = 0;
v___x_154_ = lean_obj_once(&l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__1, &l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__1_once, _init_l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___closed__1);
v___x_155_ = l_Lake_Job_mapM___redArg(v___x_142_, v_infoJob_144_, v___f_143_, v___x_152_, v___x_153_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___x_154_);
v___x_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v___y_150_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___boxed(lean_object* v___x_157_, lean_object* v___f_158_, lean_object* v_infoJob_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1(v___x_157_, v___f_158_, v_infoJob_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec(v___y_161_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__2(uint8_t v_supportInterpreter_168_, lean_object* v_pkg_169_, lean_object* v_config_170_, lean_object* v_name_171_, lean_object* v_root_172_, lean_object* v___x_173_, lean_object* v___f_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_){
_start:
{
if (v_supportInterpreter_168_ == 0)
{
lean_object* v_keyName_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v_keyName_182_ = lean_ctor_get(v_pkg_169_, 2);
lean_inc(v_keyName_182_);
v___x_183_ = l_Lake_LeanExeConfig_toLeanLibConfig___redArg(v_config_170_);
v___x_184_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_184_, 0, v_pkg_169_);
lean_ctor_set(v___x_184_, 1, v_name_171_);
lean_ctor_set(v___x_184_, 2, v___x_183_);
lean_inc(v_root_172_);
v___x_185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v_root_172_);
v___x_186_ = l_Lake_Module_linkInfoNoExportFacet;
v___x_187_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_187_, 0, v_keyName_182_);
lean_ctor_set(v___x_187_, 1, v_root_172_);
v___x_188_ = l_Lake_Module_keyword;
v___x_189_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_189_, 0, v___x_187_);
lean_ctor_set(v___x_189_, 1, v___x_188_);
lean_ctor_set(v___x_189_, 2, v___x_185_);
lean_ctor_set(v___x_189_, 3, v___x_186_);
lean_inc_ref(v___y_175_);
lean_inc_ref(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
lean_inc(v___x_173_);
v___x_190_ = lean_apply_7(v___y_175_, v___x_189_, v___x_173_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, lean_box(0));
if (lean_obj_tag(v___x_190_) == 0)
{
lean_object* v_a_191_; lean_object* v_a_192_; lean_object* v___x_193_; 
v_a_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_a_191_);
v_a_192_ = lean_ctor_get(v___x_190_, 1);
lean_inc(v_a_192_);
lean_dec_ref_known(v___x_190_, 2);
lean_inc_ref(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
v___x_193_ = lean_apply_8(v___f_174_, v_a_191_, v___y_175_, v___x_173_, v___y_177_, v___y_178_, v___y_179_, v_a_192_, lean_box(0));
return v___x_193_;
}
else
{
lean_object* v_a_194_; lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_202_; 
lean_dec_ref(v___y_175_);
lean_dec_ref(v___f_174_);
lean_dec(v___x_173_);
v_a_194_ = lean_ctor_get(v___x_190_, 0);
v_a_195_ = lean_ctor_get(v___x_190_, 1);
v_isSharedCheck_202_ = !lean_is_exclusive(v___x_190_);
if (v_isSharedCheck_202_ == 0)
{
v___x_197_ = v___x_190_;
v_isShared_198_ = v_isSharedCheck_202_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_inc(v_a_194_);
lean_dec(v___x_190_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_202_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_200_; 
if (v_isShared_198_ == 0)
{
v___x_200_ = v___x_197_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_a_194_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v_a_195_);
v___x_200_ = v_reuseFailAlloc_201_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
return v___x_200_;
}
}
}
}
else
{
lean_object* v_keyName_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v_keyName_203_ = lean_ctor_get(v_pkg_169_, 2);
lean_inc(v_keyName_203_);
v___x_204_ = l_Lake_LeanExeConfig_toLeanLibConfig___redArg(v_config_170_);
v___x_205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_205_, 0, v_pkg_169_);
lean_ctor_set(v___x_205_, 1, v_name_171_);
lean_ctor_set(v___x_205_, 2, v___x_204_);
lean_inc(v_root_172_);
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v_root_172_);
v___x_207_ = l_Lake_Module_linkInfoExportFacet;
v___x_208_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_208_, 0, v_keyName_203_);
lean_ctor_set(v___x_208_, 1, v_root_172_);
v___x_209_ = l_Lake_Module_keyword;
v___x_210_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_210_, 0, v___x_208_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
lean_ctor_set(v___x_210_, 2, v___x_206_);
lean_ctor_set(v___x_210_, 3, v___x_207_);
lean_inc_ref(v___y_175_);
lean_inc_ref(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
lean_inc(v___x_173_);
v___x_211_ = lean_apply_7(v___y_175_, v___x_210_, v___x_173_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, lean_box(0));
if (lean_obj_tag(v___x_211_) == 0)
{
lean_object* v_a_212_; lean_object* v_a_213_; lean_object* v___x_214_; 
v_a_212_ = lean_ctor_get(v___x_211_, 0);
lean_inc(v_a_212_);
v_a_213_ = lean_ctor_get(v___x_211_, 1);
lean_inc(v_a_213_);
lean_dec_ref_known(v___x_211_, 2);
lean_inc_ref(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
v___x_214_ = lean_apply_8(v___f_174_, v_a_212_, v___y_175_, v___x_173_, v___y_177_, v___y_178_, v___y_179_, v_a_213_, lean_box(0));
return v___x_214_;
}
else
{
lean_object* v_a_215_; lean_object* v_a_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_223_; 
lean_dec_ref(v___y_175_);
lean_dec_ref(v___f_174_);
lean_dec(v___x_173_);
v_a_215_ = lean_ctor_get(v___x_211_, 0);
v_a_216_ = lean_ctor_get(v___x_211_, 1);
v_isSharedCheck_223_ = !lean_is_exclusive(v___x_211_);
if (v_isSharedCheck_223_ == 0)
{
v___x_218_ = v___x_211_;
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_a_216_);
lean_inc(v_a_215_);
lean_dec(v___x_211_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_221_; 
if (v_isShared_219_ == 0)
{
v___x_221_ = v___x_218_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v_a_215_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_a_216_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__2___boxed(lean_object* v_supportInterpreter_224_, lean_object* v_pkg_225_, lean_object* v_config_226_, lean_object* v_name_227_, lean_object* v_root_228_, lean_object* v___x_229_, lean_object* v___f_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
uint8_t v_supportInterpreter_boxed_238_; lean_object* v_res_239_; 
v_supportInterpreter_boxed_238_ = lean_unbox(v_supportInterpreter_224_);
v_res_239_ = l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__2(v_supportInterpreter_boxed_238_, v_pkg_225_, v_config_226_, v_name_227_, v_root_228_, v___x_229_, v___f_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
lean_dec_ref(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec(v___y_232_);
lean_dec(v_config_226_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe(lean_object* v_self_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_config_249_; lean_object* v_pkg_250_; lean_object* v_name_251_; lean_object* v_root_252_; lean_object* v_exeName_253_; uint8_t v_supportInterpreter_254_; lean_object* v___x_255_; lean_object* v___f_256_; lean_object* v___x_257_; lean_object* v___f_258_; uint8_t v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___f_265_; uint8_t v___x_266_; lean_object* v___x_267_; 
v_config_249_ = lean_ctor_get(v_self_241_, 2);
lean_inc(v_config_249_);
v_pkg_250_ = lean_ctor_get(v_self_241_, 0);
lean_inc_ref_n(v_pkg_250_, 3);
v_name_251_ = lean_ctor_get(v_self_241_, 1);
lean_inc_n(v_name_251_, 2);
v_root_252_ = lean_ctor_get(v_config_249_, 2);
lean_inc(v_root_252_);
v_exeName_253_ = lean_ctor_get(v_config_249_, 3);
v_supportInterpreter_254_ = lean_ctor_get_uint8(v_config_249_, sizeof(void*)*7);
v___x_255_ = lean_box(v_supportInterpreter_254_);
lean_inc_ref(v_exeName_253_);
v___f_256_ = lean_alloc_closure((void*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__0___boxed), 12, 4);
lean_closure_set(v___f_256_, 0, v_self_241_);
lean_closure_set(v___f_256_, 1, v_pkg_250_);
lean_closure_set(v___f_256_, 2, v_exeName_253_);
lean_closure_set(v___f_256_, 3, v___x_255_);
v___x_257_ = l_Lake_instDataKindFilePath;
v___f_258_ = lean_alloc_closure((void*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__1___boxed), 10, 2);
lean_closure_set(v___f_258_, 0, v___x_257_);
lean_closure_set(v___f_258_, 1, v___f_256_);
v___x_259_ = 1;
v___x_260_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_251_, v___x_259_);
v___x_261_ = ((lean_object*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___closed__0));
v___x_262_ = lean_string_append(v___x_260_, v___x_261_);
v___x_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_263_, 0, v_pkg_250_);
v___x_264_ = lean_box(v_supportInterpreter_254_);
v___f_265_ = lean_alloc_closure((void*)(l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___lam__2___boxed), 14, 7);
lean_closure_set(v___f_265_, 0, v___x_264_);
lean_closure_set(v___f_265_, 1, v_pkg_250_);
lean_closure_set(v___f_265_, 2, v_config_249_);
lean_closure_set(v___f_265_, 3, v_name_251_);
lean_closure_set(v___f_265_, 4, v_root_252_);
lean_closure_set(v___f_265_, 5, v___x_263_);
lean_closure_set(v___f_265_, 6, v___f_258_);
v___x_266_ = 0;
v___x_267_ = l_Lake_ensureJob___redArg(v___x_257_, v___f_265_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
if (lean_obj_tag(v___x_267_) == 0)
{
lean_object* v_a_268_; lean_object* v_a_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_292_; 
v_a_268_ = lean_ctor_get(v___x_267_, 0);
v_a_269_ = lean_ctor_get(v___x_267_, 1);
v_isSharedCheck_292_ = !lean_is_exclusive(v___x_267_);
if (v_isSharedCheck_292_ == 0)
{
v___x_271_ = v___x_267_;
v_isShared_272_ = v_isSharedCheck_292_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_a_269_);
lean_inc(v_a_268_);
lean_dec(v___x_267_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_292_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v_task_273_; lean_object* v_kind_274_; lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_290_; 
v_task_273_ = lean_ctor_get(v_a_268_, 0);
v_kind_274_ = lean_ctor_get(v_a_268_, 1);
v_isSharedCheck_290_ = !lean_is_exclusive(v_a_268_);
if (v_isSharedCheck_290_ == 0)
{
lean_object* v_unused_291_; 
v_unused_291_ = lean_ctor_get(v_a_268_, 2);
lean_dec(v_unused_291_);
v___x_276_ = v_a_268_;
v_isShared_277_ = v_isSharedCheck_290_;
goto v_resetjp_275_;
}
else
{
lean_inc(v_kind_274_);
lean_inc(v_task_273_);
lean_dec(v_a_268_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_290_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v_registeredJobs_278_; lean_object* v_job_280_; 
v_registeredJobs_278_ = lean_ctor_get(v_a_246_, 4);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 2, v___x_262_);
v_job_280_ = v___x_276_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_task_273_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_kind_274_);
lean_ctor_set(v_reuseFailAlloc_289_, 2, v___x_262_);
v_job_280_ = v_reuseFailAlloc_289_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_287_; 
lean_ctor_set_uint8(v_job_280_, sizeof(void*)*3, v___x_266_);
v___x_281_ = lean_st_ref_take(v_registeredJobs_278_);
lean_inc_ref(v_job_280_);
v___x_282_ = l_Lake_Job_toOpaque___redArg(v_job_280_);
v___x_283_ = lean_array_push(v___x_281_, v___x_282_);
v___x_284_ = lean_st_ref_put(v_registeredJobs_278_, v___x_283_);
v___x_285_ = l_Lake_Job_renew___redArg(v_job_280_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 0, v___x_285_);
v___x_287_ = v___x_271_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_a_269_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_262_);
return v___x_267_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe___boxed(lean_object* v_self_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildExe(v_self_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
lean_dec_ref(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec(v_a_296_);
lean_dec(v_a_295_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0(uint8_t v_fmt_302_, lean_object* v_a_303_){
_start:
{
if (v_fmt_302_ == 0)
{
return v_a_303_;
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_304_ = l_Lake_mkRelPathString(v_a_303_);
v___x_305_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
v___x_306_ = l_Lean_Json_compress(v___x_305_);
return v___x_306_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0___boxed(lean_object* v_fmt_307_, lean_object* v_a_308_){
_start:
{
uint8_t v_fmt_boxed_309_; lean_object* v_res_310_; 
v_fmt_boxed_309_ = lean_unbox(v_fmt_307_);
v_res_310_ = l_Lake_formatQuery___at___00Lake_LeanExe_exeFacetConfig_spec__0(v_fmt_boxed_309_, v_a_308_);
return v_res_310_;
}
}
static lean_object* _init_l_Lake_LeanExe_exeFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_313_; uint8_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___f_313_ = ((lean_object*)(l_Lake_LeanExe_exeFacetConfig___closed__0));
v___x_314_ = 1;
v___x_315_ = l_Lake_instDataKindFilePath;
v___x_316_ = ((lean_object*)(l_Lake_LeanExe_exeFacetConfig___closed__1));
v___x_317_ = l_Lake_LeanExe_keyword;
v___x_318_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_318_, 0, v___x_317_);
lean_ctor_set(v___x_318_, 1, v___x_316_);
lean_ctor_set(v___x_318_, 2, v___x_315_);
lean_ctor_set(v___x_318_, 3, v___f_313_);
lean_ctor_set_uint8(v___x_318_, sizeof(void*)*4, v___x_314_);
lean_ctor_set_uint8(v___x_318_, sizeof(void*)*4 + 1, v___x_314_);
return v___x_318_;
}
}
static lean_object* _init_l_Lake_LeanExe_exeFacetConfig(void){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = lean_obj_once(&l_Lake_LeanExe_exeFacetConfig___closed__2, &l_Lake_LeanExe_exeFacetConfig___closed__2_once, _init_l_Lake_LeanExe_exeFacetConfig___closed__2);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault(lean_object* v_lib_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
lean_object* v_pkg_328_; lean_object* v_name_329_; lean_object* v_keyName_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v_pkg_328_ = lean_ctor_get(v_lib_320_, 0);
v_name_329_ = lean_ctor_get(v_lib_320_, 1);
v_keyName_330_ = lean_ctor_get(v_pkg_328_, 2);
v___x_331_ = l_Lake_LeanExe_exeFacet;
lean_inc(v_name_329_);
lean_inc(v_keyName_330_);
v___x_332_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_332_, 0, v_keyName_330_);
lean_ctor_set(v___x_332_, 1, v_name_329_);
v___x_333_ = l_Lake_LeanExe_keyword;
v___x_334_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_334_, 0, v___x_332_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
lean_ctor_set(v___x_334_, 2, v_lib_320_);
lean_ctor_set(v___x_334_, 3, v___x_331_);
lean_inc_ref(v_a_325_);
lean_inc_ref(v_a_324_);
lean_inc(v_a_323_);
lean_inc(v_a_322_);
v___x_335_ = lean_apply_7(v_a_321_, v___x_334_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, lean_box(0));
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault___boxed(lean_object* v_lib_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l___private_Lake_Build_Executable_0__Lake_LeanExe_recBuildDefault(v_lib_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec(v_a_339_);
lean_dec(v_a_338_);
return v_res_344_;
}
}
static lean_object* _init_l_Lake_LeanExe_defaultFacetConfig___closed__1(void){
_start:
{
uint8_t v___x_346_; lean_object* v___f_347_; uint8_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_346_ = 0;
v___f_347_ = ((lean_object*)(l_Lake_LeanExe_exeFacetConfig___closed__0));
v___x_348_ = 1;
v___x_349_ = l_Lake_instDataKindFilePath;
v___x_350_ = ((lean_object*)(l_Lake_LeanExe_defaultFacetConfig___closed__0));
v___x_351_ = l_Lake_LeanExe_keyword;
v___x_352_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v___x_350_);
lean_ctor_set(v___x_352_, 2, v___x_349_);
lean_ctor_set(v___x_352_, 3, v___f_347_);
lean_ctor_set_uint8(v___x_352_, sizeof(void*)*4, v___x_348_);
lean_ctor_set_uint8(v___x_352_, sizeof(void*)*4 + 1, v___x_346_);
return v___x_352_;
}
}
static lean_object* _init_l_Lake_LeanExe_defaultFacetConfig(void){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = lean_obj_once(&l_Lake_LeanExe_defaultFacetConfig___closed__1, &l_Lake_LeanExe_defaultFacetConfig___closed__1_once, _init_l_Lake_LeanExe_defaultFacetConfig___closed__1);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(lean_object* v_k_354_, lean_object* v_v_355_, lean_object* v_t_356_){
_start:
{
if (lean_obj_tag(v_t_356_) == 0)
{
lean_object* v_size_357_; lean_object* v_k_358_; lean_object* v_v_359_; lean_object* v_l_360_; lean_object* v_r_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_641_; 
v_size_357_ = lean_ctor_get(v_t_356_, 0);
v_k_358_ = lean_ctor_get(v_t_356_, 1);
v_v_359_ = lean_ctor_get(v_t_356_, 2);
v_l_360_ = lean_ctor_get(v_t_356_, 3);
v_r_361_ = lean_ctor_get(v_t_356_, 4);
v_isSharedCheck_641_ = !lean_is_exclusive(v_t_356_);
if (v_isSharedCheck_641_ == 0)
{
v___x_363_ = v_t_356_;
v_isShared_364_ = v_isSharedCheck_641_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_r_361_);
lean_inc(v_l_360_);
lean_inc(v_v_359_);
lean_inc(v_k_358_);
lean_inc(v_size_357_);
lean_dec(v_t_356_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_641_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
uint8_t v___x_365_; 
v___x_365_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_354_, v_k_358_);
switch(v___x_365_)
{
case 0:
{
lean_object* v_impl_366_; lean_object* v___x_367_; 
lean_dec(v_size_357_);
v_impl_366_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(v_k_354_, v_v_355_, v_l_360_);
v___x_367_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_361_) == 0)
{
lean_object* v_size_368_; lean_object* v_size_369_; lean_object* v_k_370_; lean_object* v_v_371_; lean_object* v_l_372_; lean_object* v_r_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v_size_368_ = lean_ctor_get(v_r_361_, 0);
v_size_369_ = lean_ctor_get(v_impl_366_, 0);
v_k_370_ = lean_ctor_get(v_impl_366_, 1);
v_v_371_ = lean_ctor_get(v_impl_366_, 2);
v_l_372_ = lean_ctor_get(v_impl_366_, 3);
v_r_373_ = lean_ctor_get(v_impl_366_, 4);
lean_inc(v_r_373_);
v___x_374_ = lean_unsigned_to_nat(3u);
v___x_375_ = lean_nat_mul(v___x_374_, v_size_368_);
v___x_376_ = lean_nat_dec_lt(v___x_375_, v_size_369_);
lean_dec(v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_380_; 
lean_dec(v_r_373_);
v___x_377_ = lean_nat_add(v___x_367_, v_size_369_);
v___x_378_ = lean_nat_add(v___x_377_, v_size_368_);
lean_dec(v___x_377_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 3, v_impl_366_);
lean_ctor_set(v___x_363_, 0, v___x_378_);
v___x_380_ = v___x_363_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_378_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v_impl_366_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v_r_361_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
else
{
lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_447_; 
lean_inc(v_l_372_);
lean_inc(v_v_371_);
lean_inc(v_k_370_);
lean_inc(v_size_369_);
v_isSharedCheck_447_ = !lean_is_exclusive(v_impl_366_);
if (v_isSharedCheck_447_ == 0)
{
lean_object* v_unused_448_; lean_object* v_unused_449_; lean_object* v_unused_450_; lean_object* v_unused_451_; lean_object* v_unused_452_; 
v_unused_448_ = lean_ctor_get(v_impl_366_, 4);
lean_dec(v_unused_448_);
v_unused_449_ = lean_ctor_get(v_impl_366_, 3);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_impl_366_, 2);
lean_dec(v_unused_450_);
v_unused_451_ = lean_ctor_get(v_impl_366_, 1);
lean_dec(v_unused_451_);
v_unused_452_ = lean_ctor_get(v_impl_366_, 0);
lean_dec(v_unused_452_);
v___x_383_ = v_impl_366_;
v_isShared_384_ = v_isSharedCheck_447_;
goto v_resetjp_382_;
}
else
{
lean_dec(v_impl_366_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_447_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v_size_385_; lean_object* v_size_386_; lean_object* v_k_387_; lean_object* v_v_388_; lean_object* v_l_389_; lean_object* v_r_390_; lean_object* v___x_391_; lean_object* v___x_392_; uint8_t v___x_393_; 
v_size_385_ = lean_ctor_get(v_l_372_, 0);
v_size_386_ = lean_ctor_get(v_r_373_, 0);
v_k_387_ = lean_ctor_get(v_r_373_, 1);
v_v_388_ = lean_ctor_get(v_r_373_, 2);
v_l_389_ = lean_ctor_get(v_r_373_, 3);
v_r_390_ = lean_ctor_get(v_r_373_, 4);
v___x_391_ = lean_unsigned_to_nat(2u);
v___x_392_ = lean_nat_mul(v___x_391_, v_size_385_);
v___x_393_ = lean_nat_dec_lt(v_size_386_, v___x_392_);
lean_dec(v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_422_; 
lean_inc(v_r_390_);
lean_inc(v_l_389_);
lean_inc(v_v_388_);
lean_inc(v_k_387_);
v_isSharedCheck_422_ = !lean_is_exclusive(v_r_373_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; lean_object* v_unused_424_; lean_object* v_unused_425_; lean_object* v_unused_426_; lean_object* v_unused_427_; 
v_unused_423_ = lean_ctor_get(v_r_373_, 4);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v_r_373_, 3);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v_r_373_, 2);
lean_dec(v_unused_425_);
v_unused_426_ = lean_ctor_get(v_r_373_, 1);
lean_dec(v_unused_426_);
v_unused_427_ = lean_ctor_get(v_r_373_, 0);
lean_dec(v_unused_427_);
v___x_395_ = v_r_373_;
v_isShared_396_ = v_isSharedCheck_422_;
goto v_resetjp_394_;
}
else
{
lean_dec(v_r_373_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_422_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___x_410_; lean_object* v___y_412_; 
v___x_397_ = lean_nat_add(v___x_367_, v_size_369_);
lean_dec(v_size_369_);
v___x_398_ = lean_nat_add(v___x_397_, v_size_368_);
lean_dec(v___x_397_);
v___x_410_ = lean_nat_add(v___x_367_, v_size_385_);
if (lean_obj_tag(v_l_389_) == 0)
{
lean_object* v_size_420_; 
v_size_420_ = lean_ctor_get(v_l_389_, 0);
lean_inc(v_size_420_);
v___y_412_ = v_size_420_;
goto v___jp_411_;
}
else
{
lean_object* v___x_421_; 
v___x_421_ = lean_unsigned_to_nat(0u);
v___y_412_ = v___x_421_;
goto v___jp_411_;
}
v___jp_399_:
{
lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_403_ = lean_nat_add(v___y_401_, v___y_402_);
lean_dec(v___y_402_);
lean_dec(v___y_401_);
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 4, v_r_361_);
lean_ctor_set(v___x_395_, 3, v_r_390_);
lean_ctor_set(v___x_395_, 2, v_v_359_);
lean_ctor_set(v___x_395_, 1, v_k_358_);
lean_ctor_set(v___x_395_, 0, v___x_403_);
v___x_405_ = v___x_395_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_403_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_409_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_409_, 3, v_r_390_);
lean_ctor_set(v_reuseFailAlloc_409_, 4, v_r_361_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_407_; 
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 4, v___x_405_);
lean_ctor_set(v___x_383_, 3, v___y_400_);
lean_ctor_set(v___x_383_, 2, v_v_388_);
lean_ctor_set(v___x_383_, 1, v_k_387_);
lean_ctor_set(v___x_383_, 0, v___x_398_);
v___x_407_ = v___x_383_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v_k_387_);
lean_ctor_set(v_reuseFailAlloc_408_, 2, v_v_388_);
lean_ctor_set(v_reuseFailAlloc_408_, 3, v___y_400_);
lean_ctor_set(v_reuseFailAlloc_408_, 4, v___x_405_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
v___jp_411_:
{
lean_object* v___x_413_; lean_object* v___x_415_; 
v___x_413_ = lean_nat_add(v___x_410_, v___y_412_);
lean_dec(v___y_412_);
lean_dec(v___x_410_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v_l_389_);
lean_ctor_set(v___x_363_, 3, v_l_372_);
lean_ctor_set(v___x_363_, 2, v_v_371_);
lean_ctor_set(v___x_363_, 1, v_k_370_);
lean_ctor_set(v___x_363_, 0, v___x_413_);
v___x_415_ = v___x_363_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_k_370_);
lean_ctor_set(v_reuseFailAlloc_419_, 2, v_v_371_);
lean_ctor_set(v_reuseFailAlloc_419_, 3, v_l_372_);
lean_ctor_set(v_reuseFailAlloc_419_, 4, v_l_389_);
v___x_415_ = v_reuseFailAlloc_419_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_416_; 
v___x_416_ = lean_nat_add(v___x_367_, v_size_368_);
if (lean_obj_tag(v_r_390_) == 0)
{
lean_object* v_size_417_; 
v_size_417_ = lean_ctor_get(v_r_390_, 0);
lean_inc(v_size_417_);
v___y_400_ = v___x_415_;
v___y_401_ = v___x_416_;
v___y_402_ = v_size_417_;
goto v___jp_399_;
}
else
{
lean_object* v___x_418_; 
v___x_418_ = lean_unsigned_to_nat(0u);
v___y_400_ = v___x_415_;
v___y_401_ = v___x_416_;
v___y_402_ = v___x_418_;
goto v___jp_399_;
}
}
}
}
}
else
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
lean_del_object(v___x_363_);
v___x_428_ = lean_nat_add(v___x_367_, v_size_369_);
lean_dec(v_size_369_);
v___x_429_ = lean_nat_add(v___x_428_, v_size_368_);
lean_dec(v___x_428_);
v___x_430_ = lean_nat_add(v___x_367_, v_size_368_);
v___x_431_ = lean_nat_add(v___x_430_, v_size_386_);
lean_dec(v___x_430_);
lean_inc_ref(v_r_361_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 4, v_r_361_);
lean_ctor_set(v___x_383_, 3, v_r_373_);
lean_ctor_set(v___x_383_, 2, v_v_359_);
lean_ctor_set(v___x_383_, 1, v_k_358_);
lean_ctor_set(v___x_383_, 0, v___x_431_);
v___x_433_ = v___x_383_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_446_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_446_, 3, v_r_373_);
lean_ctor_set(v_reuseFailAlloc_446_, 4, v_r_361_);
v___x_433_ = v_reuseFailAlloc_446_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_440_; 
v_isSharedCheck_440_ = !lean_is_exclusive(v_r_361_);
if (v_isSharedCheck_440_ == 0)
{
lean_object* v_unused_441_; lean_object* v_unused_442_; lean_object* v_unused_443_; lean_object* v_unused_444_; lean_object* v_unused_445_; 
v_unused_441_ = lean_ctor_get(v_r_361_, 4);
lean_dec(v_unused_441_);
v_unused_442_ = lean_ctor_get(v_r_361_, 3);
lean_dec(v_unused_442_);
v_unused_443_ = lean_ctor_get(v_r_361_, 2);
lean_dec(v_unused_443_);
v_unused_444_ = lean_ctor_get(v_r_361_, 1);
lean_dec(v_unused_444_);
v_unused_445_ = lean_ctor_get(v_r_361_, 0);
lean_dec(v_unused_445_);
v___x_435_ = v_r_361_;
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
else
{
lean_dec(v_r_361_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 4, v___x_433_);
lean_ctor_set(v___x_435_, 3, v_l_372_);
lean_ctor_set(v___x_435_, 2, v_v_371_);
lean_ctor_set(v___x_435_, 1, v_k_370_);
lean_ctor_set(v___x_435_, 0, v___x_429_);
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v_k_370_);
lean_ctor_set(v_reuseFailAlloc_439_, 2, v_v_371_);
lean_ctor_set(v_reuseFailAlloc_439_, 3, v_l_372_);
lean_ctor_set(v_reuseFailAlloc_439_, 4, v___x_433_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_453_; 
v_l_453_ = lean_ctor_get(v_impl_366_, 3);
if (lean_obj_tag(v_l_453_) == 0)
{
lean_object* v_r_454_; lean_object* v_k_455_; lean_object* v_v_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_467_; 
lean_inc_ref(v_l_453_);
v_r_454_ = lean_ctor_get(v_impl_366_, 4);
v_k_455_ = lean_ctor_get(v_impl_366_, 1);
v_v_456_ = lean_ctor_get(v_impl_366_, 2);
v_isSharedCheck_467_ = !lean_is_exclusive(v_impl_366_);
if (v_isSharedCheck_467_ == 0)
{
lean_object* v_unused_468_; lean_object* v_unused_469_; 
v_unused_468_ = lean_ctor_get(v_impl_366_, 3);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_impl_366_, 0);
lean_dec(v_unused_469_);
v___x_458_ = v_impl_366_;
v_isShared_459_ = v_isSharedCheck_467_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_r_454_);
lean_inc(v_v_456_);
lean_inc(v_k_455_);
lean_dec(v_impl_366_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_467_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_460_; lean_object* v___x_462_; 
v___x_460_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_454_);
if (v_isShared_459_ == 0)
{
lean_ctor_set(v___x_458_, 3, v_r_454_);
lean_ctor_set(v___x_458_, 2, v_v_359_);
lean_ctor_set(v___x_458_, 1, v_k_358_);
lean_ctor_set(v___x_458_, 0, v___x_367_);
v___x_462_ = v___x_458_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v___x_367_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_466_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_466_, 3, v_r_454_);
lean_ctor_set(v_reuseFailAlloc_466_, 4, v_r_454_);
v___x_462_ = v_reuseFailAlloc_466_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
lean_object* v___x_464_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v___x_462_);
lean_ctor_set(v___x_363_, 3, v_l_453_);
lean_ctor_set(v___x_363_, 2, v_v_456_);
lean_ctor_set(v___x_363_, 1, v_k_455_);
lean_ctor_set(v___x_363_, 0, v___x_460_);
v___x_464_ = v___x_363_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_460_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_k_455_);
lean_ctor_set(v_reuseFailAlloc_465_, 2, v_v_456_);
lean_ctor_set(v_reuseFailAlloc_465_, 3, v_l_453_);
lean_ctor_set(v_reuseFailAlloc_465_, 4, v___x_462_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
}
else
{
lean_object* v_r_470_; 
v_r_470_ = lean_ctor_get(v_impl_366_, 4);
lean_inc(v_r_470_);
if (lean_obj_tag(v_r_470_) == 0)
{
lean_object* v_k_471_; lean_object* v_v_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_495_; 
lean_inc(v_l_453_);
v_k_471_ = lean_ctor_get(v_impl_366_, 1);
v_v_472_ = lean_ctor_get(v_impl_366_, 2);
v_isSharedCheck_495_ = !lean_is_exclusive(v_impl_366_);
if (v_isSharedCheck_495_ == 0)
{
lean_object* v_unused_496_; lean_object* v_unused_497_; lean_object* v_unused_498_; 
v_unused_496_ = lean_ctor_get(v_impl_366_, 4);
lean_dec(v_unused_496_);
v_unused_497_ = lean_ctor_get(v_impl_366_, 3);
lean_dec(v_unused_497_);
v_unused_498_ = lean_ctor_get(v_impl_366_, 0);
lean_dec(v_unused_498_);
v___x_474_ = v_impl_366_;
v_isShared_475_ = v_isSharedCheck_495_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_v_472_);
lean_inc(v_k_471_);
lean_dec(v_impl_366_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_495_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v_k_476_; lean_object* v_v_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_491_; 
v_k_476_ = lean_ctor_get(v_r_470_, 1);
v_v_477_ = lean_ctor_get(v_r_470_, 2);
v_isSharedCheck_491_ = !lean_is_exclusive(v_r_470_);
if (v_isSharedCheck_491_ == 0)
{
lean_object* v_unused_492_; lean_object* v_unused_493_; lean_object* v_unused_494_; 
v_unused_492_ = lean_ctor_get(v_r_470_, 4);
lean_dec(v_unused_492_);
v_unused_493_ = lean_ctor_get(v_r_470_, 3);
lean_dec(v_unused_493_);
v_unused_494_ = lean_ctor_get(v_r_470_, 0);
lean_dec(v_unused_494_);
v___x_479_ = v_r_470_;
v_isShared_480_ = v_isSharedCheck_491_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_v_477_);
lean_inc(v_k_476_);
lean_dec(v_r_470_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_491_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_481_; lean_object* v___x_483_; 
v___x_481_ = lean_unsigned_to_nat(3u);
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 4, v_l_453_);
lean_ctor_set(v___x_479_, 3, v_l_453_);
lean_ctor_set(v___x_479_, 2, v_v_472_);
lean_ctor_set(v___x_479_, 1, v_k_471_);
lean_ctor_set(v___x_479_, 0, v___x_367_);
v___x_483_ = v___x_479_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_367_);
lean_ctor_set(v_reuseFailAlloc_490_, 1, v_k_471_);
lean_ctor_set(v_reuseFailAlloc_490_, 2, v_v_472_);
lean_ctor_set(v_reuseFailAlloc_490_, 3, v_l_453_);
lean_ctor_set(v_reuseFailAlloc_490_, 4, v_l_453_);
v___x_483_ = v_reuseFailAlloc_490_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
lean_object* v___x_485_; 
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 4, v_l_453_);
lean_ctor_set(v___x_474_, 2, v_v_359_);
lean_ctor_set(v___x_474_, 1, v_k_358_);
lean_ctor_set(v___x_474_, 0, v___x_367_);
v___x_485_ = v___x_474_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_367_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_l_453_);
lean_ctor_set(v_reuseFailAlloc_489_, 4, v_l_453_);
v___x_485_ = v_reuseFailAlloc_489_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
lean_object* v___x_487_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v___x_485_);
lean_ctor_set(v___x_363_, 3, v___x_483_);
lean_ctor_set(v___x_363_, 2, v_v_477_);
lean_ctor_set(v___x_363_, 1, v_k_476_);
lean_ctor_set(v___x_363_, 0, v___x_481_);
v___x_487_ = v___x_363_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_481_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_k_476_);
lean_ctor_set(v_reuseFailAlloc_488_, 2, v_v_477_);
lean_ctor_set(v_reuseFailAlloc_488_, 3, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_488_, 4, v___x_485_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
}
}
else
{
lean_object* v___x_499_; lean_object* v___x_501_; 
v___x_499_ = lean_unsigned_to_nat(2u);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v_r_470_);
lean_ctor_set(v___x_363_, 3, v_impl_366_);
lean_ctor_set(v___x_363_, 0, v___x_499_);
v___x_501_ = v___x_363_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v___x_499_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_502_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_502_, 3, v_impl_366_);
lean_ctor_set(v_reuseFailAlloc_502_, 4, v_r_470_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
}
case 1:
{
lean_object* v___x_504_; 
lean_dec(v_v_359_);
lean_dec(v_k_358_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 2, v_v_355_);
lean_ctor_set(v___x_363_, 1, v_k_354_);
v___x_504_ = v___x_363_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_size_357_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_k_354_);
lean_ctor_set(v_reuseFailAlloc_505_, 2, v_v_355_);
lean_ctor_set(v_reuseFailAlloc_505_, 3, v_l_360_);
lean_ctor_set(v_reuseFailAlloc_505_, 4, v_r_361_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
default: 
{
lean_object* v_impl_506_; lean_object* v___x_507_; 
lean_dec(v_size_357_);
v_impl_506_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(v_k_354_, v_v_355_, v_r_361_);
v___x_507_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_360_) == 0)
{
lean_object* v_size_508_; lean_object* v_size_509_; lean_object* v_k_510_; lean_object* v_v_511_; lean_object* v_l_512_; lean_object* v_r_513_; lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v___x_516_; 
v_size_508_ = lean_ctor_get(v_l_360_, 0);
v_size_509_ = lean_ctor_get(v_impl_506_, 0);
v_k_510_ = lean_ctor_get(v_impl_506_, 1);
v_v_511_ = lean_ctor_get(v_impl_506_, 2);
v_l_512_ = lean_ctor_get(v_impl_506_, 3);
lean_inc(v_l_512_);
v_r_513_ = lean_ctor_get(v_impl_506_, 4);
v___x_514_ = lean_unsigned_to_nat(3u);
v___x_515_ = lean_nat_mul(v___x_514_, v_size_508_);
v___x_516_ = lean_nat_dec_lt(v___x_515_, v_size_509_);
lean_dec(v___x_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_520_; 
lean_dec(v_l_512_);
v___x_517_ = lean_nat_add(v___x_507_, v_size_508_);
v___x_518_ = lean_nat_add(v___x_517_, v_size_509_);
lean_dec(v___x_517_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v_impl_506_);
lean_ctor_set(v___x_363_, 0, v___x_518_);
v___x_520_ = v___x_363_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_521_, 3, v_l_360_);
lean_ctor_set(v_reuseFailAlloc_521_, 4, v_impl_506_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
else
{
lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_585_; 
lean_inc(v_r_513_);
lean_inc(v_v_511_);
lean_inc(v_k_510_);
lean_inc(v_size_509_);
v_isSharedCheck_585_ = !lean_is_exclusive(v_impl_506_);
if (v_isSharedCheck_585_ == 0)
{
lean_object* v_unused_586_; lean_object* v_unused_587_; lean_object* v_unused_588_; lean_object* v_unused_589_; lean_object* v_unused_590_; 
v_unused_586_ = lean_ctor_get(v_impl_506_, 4);
lean_dec(v_unused_586_);
v_unused_587_ = lean_ctor_get(v_impl_506_, 3);
lean_dec(v_unused_587_);
v_unused_588_ = lean_ctor_get(v_impl_506_, 2);
lean_dec(v_unused_588_);
v_unused_589_ = lean_ctor_get(v_impl_506_, 1);
lean_dec(v_unused_589_);
v_unused_590_ = lean_ctor_get(v_impl_506_, 0);
lean_dec(v_unused_590_);
v___x_523_ = v_impl_506_;
v_isShared_524_ = v_isSharedCheck_585_;
goto v_resetjp_522_;
}
else
{
lean_dec(v_impl_506_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_585_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v_size_525_; lean_object* v_k_526_; lean_object* v_v_527_; lean_object* v_l_528_; lean_object* v_r_529_; lean_object* v_size_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v_size_525_ = lean_ctor_get(v_l_512_, 0);
v_k_526_ = lean_ctor_get(v_l_512_, 1);
v_v_527_ = lean_ctor_get(v_l_512_, 2);
v_l_528_ = lean_ctor_get(v_l_512_, 3);
v_r_529_ = lean_ctor_get(v_l_512_, 4);
v_size_530_ = lean_ctor_get(v_r_513_, 0);
v___x_531_ = lean_unsigned_to_nat(2u);
v___x_532_ = lean_nat_mul(v___x_531_, v_size_530_);
v___x_533_ = lean_nat_dec_lt(v_size_525_, v___x_532_);
lean_dec(v___x_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_561_; 
lean_inc(v_r_529_);
lean_inc(v_l_528_);
lean_inc(v_v_527_);
lean_inc(v_k_526_);
v_isSharedCheck_561_ = !lean_is_exclusive(v_l_512_);
if (v_isSharedCheck_561_ == 0)
{
lean_object* v_unused_562_; lean_object* v_unused_563_; lean_object* v_unused_564_; lean_object* v_unused_565_; lean_object* v_unused_566_; 
v_unused_562_ = lean_ctor_get(v_l_512_, 4);
lean_dec(v_unused_562_);
v_unused_563_ = lean_ctor_get(v_l_512_, 3);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_l_512_, 2);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v_l_512_, 1);
lean_dec(v_unused_565_);
v_unused_566_ = lean_ctor_get(v_l_512_, 0);
lean_dec(v_unused_566_);
v___x_535_ = v_l_512_;
v_isShared_536_ = v_isSharedCheck_561_;
goto v_resetjp_534_;
}
else
{
lean_dec(v_l_512_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_561_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_551_; 
v___x_537_ = lean_nat_add(v___x_507_, v_size_508_);
v___x_538_ = lean_nat_add(v___x_537_, v_size_509_);
lean_dec(v_size_509_);
if (lean_obj_tag(v_l_528_) == 0)
{
lean_object* v_size_559_; 
v_size_559_ = lean_ctor_get(v_l_528_, 0);
lean_inc(v_size_559_);
v___y_551_ = v_size_559_;
goto v___jp_550_;
}
else
{
lean_object* v___x_560_; 
v___x_560_ = lean_unsigned_to_nat(0u);
v___y_551_ = v___x_560_;
goto v___jp_550_;
}
v___jp_539_:
{
lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_543_ = lean_nat_add(v___y_540_, v___y_542_);
lean_dec(v___y_542_);
lean_dec(v___y_540_);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 4, v_r_513_);
lean_ctor_set(v___x_535_, 3, v_r_529_);
lean_ctor_set(v___x_535_, 2, v_v_511_);
lean_ctor_set(v___x_535_, 1, v_k_510_);
lean_ctor_set(v___x_535_, 0, v___x_543_);
v___x_545_ = v___x_535_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v___x_543_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v_r_529_);
lean_ctor_set(v_reuseFailAlloc_549_, 4, v_r_513_);
v___x_545_ = v_reuseFailAlloc_549_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 4, v___x_545_);
lean_ctor_set(v___x_523_, 3, v___y_541_);
lean_ctor_set(v___x_523_, 2, v_v_527_);
lean_ctor_set(v___x_523_, 1, v_k_526_);
lean_ctor_set(v___x_523_, 0, v___x_538_);
v___x_547_ = v___x_523_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_538_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_k_526_);
lean_ctor_set(v_reuseFailAlloc_548_, 2, v_v_527_);
lean_ctor_set(v_reuseFailAlloc_548_, 3, v___y_541_);
lean_ctor_set(v_reuseFailAlloc_548_, 4, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
v___jp_550_:
{
lean_object* v___x_552_; lean_object* v___x_554_; 
v___x_552_ = lean_nat_add(v___x_537_, v___y_551_);
lean_dec(v___y_551_);
lean_dec(v___x_537_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v_l_528_);
lean_ctor_set(v___x_363_, 0, v___x_552_);
v___x_554_ = v___x_363_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_552_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_558_, 3, v_l_360_);
lean_ctor_set(v_reuseFailAlloc_558_, 4, v_l_528_);
v___x_554_ = v_reuseFailAlloc_558_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
lean_object* v___x_555_; 
v___x_555_ = lean_nat_add(v___x_507_, v_size_530_);
if (lean_obj_tag(v_r_529_) == 0)
{
lean_object* v_size_556_; 
v_size_556_ = lean_ctor_get(v_r_529_, 0);
lean_inc(v_size_556_);
v___y_540_ = v___x_555_;
v___y_541_ = v___x_554_;
v___y_542_ = v_size_556_;
goto v___jp_539_;
}
else
{
lean_object* v___x_557_; 
v___x_557_ = lean_unsigned_to_nat(0u);
v___y_540_ = v___x_555_;
v___y_541_ = v___x_554_;
v___y_542_ = v___x_557_;
goto v___jp_539_;
}
}
}
}
}
else
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_571_; 
lean_del_object(v___x_363_);
v___x_567_ = lean_nat_add(v___x_507_, v_size_508_);
v___x_568_ = lean_nat_add(v___x_567_, v_size_509_);
lean_dec(v_size_509_);
v___x_569_ = lean_nat_add(v___x_567_, v_size_525_);
lean_dec(v___x_567_);
lean_inc_ref(v_l_360_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 4, v_l_512_);
lean_ctor_set(v___x_523_, 3, v_l_360_);
lean_ctor_set(v___x_523_, 2, v_v_359_);
lean_ctor_set(v___x_523_, 1, v_k_358_);
lean_ctor_set(v___x_523_, 0, v___x_569_);
v___x_571_ = v___x_523_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_584_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_584_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_584_, 3, v_l_360_);
lean_ctor_set(v_reuseFailAlloc_584_, 4, v_l_512_);
v___x_571_ = v_reuseFailAlloc_584_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_578_; 
v_isSharedCheck_578_ = !lean_is_exclusive(v_l_360_);
if (v_isSharedCheck_578_ == 0)
{
lean_object* v_unused_579_; lean_object* v_unused_580_; lean_object* v_unused_581_; lean_object* v_unused_582_; lean_object* v_unused_583_; 
v_unused_579_ = lean_ctor_get(v_l_360_, 4);
lean_dec(v_unused_579_);
v_unused_580_ = lean_ctor_get(v_l_360_, 3);
lean_dec(v_unused_580_);
v_unused_581_ = lean_ctor_get(v_l_360_, 2);
lean_dec(v_unused_581_);
v_unused_582_ = lean_ctor_get(v_l_360_, 1);
lean_dec(v_unused_582_);
v_unused_583_ = lean_ctor_get(v_l_360_, 0);
lean_dec(v_unused_583_);
v___x_573_ = v_l_360_;
v_isShared_574_ = v_isSharedCheck_578_;
goto v_resetjp_572_;
}
else
{
lean_dec(v_l_360_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_578_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_576_; 
if (v_isShared_574_ == 0)
{
lean_ctor_set(v___x_573_, 4, v_r_513_);
lean_ctor_set(v___x_573_, 3, v___x_571_);
lean_ctor_set(v___x_573_, 2, v_v_511_);
lean_ctor_set(v___x_573_, 1, v_k_510_);
lean_ctor_set(v___x_573_, 0, v___x_568_);
v___x_576_ = v___x_573_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_568_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_k_510_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v_v_511_);
lean_ctor_set(v_reuseFailAlloc_577_, 3, v___x_571_);
lean_ctor_set(v_reuseFailAlloc_577_, 4, v_r_513_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
return v___x_576_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_591_; 
v_l_591_ = lean_ctor_get(v_impl_506_, 3);
lean_inc(v_l_591_);
if (lean_obj_tag(v_l_591_) == 0)
{
lean_object* v_r_592_; lean_object* v_k_593_; lean_object* v_v_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_617_; 
v_r_592_ = lean_ctor_get(v_impl_506_, 4);
v_k_593_ = lean_ctor_get(v_impl_506_, 1);
v_v_594_ = lean_ctor_get(v_impl_506_, 2);
v_isSharedCheck_617_ = !lean_is_exclusive(v_impl_506_);
if (v_isSharedCheck_617_ == 0)
{
lean_object* v_unused_618_; lean_object* v_unused_619_; 
v_unused_618_ = lean_ctor_get(v_impl_506_, 3);
lean_dec(v_unused_618_);
v_unused_619_ = lean_ctor_get(v_impl_506_, 0);
lean_dec(v_unused_619_);
v___x_596_ = v_impl_506_;
v_isShared_597_ = v_isSharedCheck_617_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_r_592_);
lean_inc(v_v_594_);
lean_inc(v_k_593_);
lean_dec(v_impl_506_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_617_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v_k_598_; lean_object* v_v_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_613_; 
v_k_598_ = lean_ctor_get(v_l_591_, 1);
v_v_599_ = lean_ctor_get(v_l_591_, 2);
v_isSharedCheck_613_ = !lean_is_exclusive(v_l_591_);
if (v_isSharedCheck_613_ == 0)
{
lean_object* v_unused_614_; lean_object* v_unused_615_; lean_object* v_unused_616_; 
v_unused_614_ = lean_ctor_get(v_l_591_, 4);
lean_dec(v_unused_614_);
v_unused_615_ = lean_ctor_get(v_l_591_, 3);
lean_dec(v_unused_615_);
v_unused_616_ = lean_ctor_get(v_l_591_, 0);
lean_dec(v_unused_616_);
v___x_601_ = v_l_591_;
v_isShared_602_ = v_isSharedCheck_613_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_v_599_);
lean_inc(v_k_598_);
lean_dec(v_l_591_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_613_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_603_; lean_object* v___x_605_; 
v___x_603_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_592_, 2);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 4, v_r_592_);
lean_ctor_set(v___x_601_, 3, v_r_592_);
lean_ctor_set(v___x_601_, 2, v_v_359_);
lean_ctor_set(v___x_601_, 1, v_k_358_);
lean_ctor_set(v___x_601_, 0, v___x_507_);
v___x_605_ = v___x_601_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_612_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_612_, 3, v_r_592_);
lean_ctor_set(v_reuseFailAlloc_612_, 4, v_r_592_);
v___x_605_ = v_reuseFailAlloc_612_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
lean_object* v___x_607_; 
lean_inc(v_r_592_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 3, v_r_592_);
lean_ctor_set(v___x_596_, 0, v___x_507_);
v___x_607_ = v___x_596_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_k_593_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v_v_594_);
lean_ctor_set(v_reuseFailAlloc_611_, 3, v_r_592_);
lean_ctor_set(v_reuseFailAlloc_611_, 4, v_r_592_);
v___x_607_ = v_reuseFailAlloc_611_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
lean_object* v___x_609_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v___x_607_);
lean_ctor_set(v___x_363_, 3, v___x_605_);
lean_ctor_set(v___x_363_, 2, v_v_599_);
lean_ctor_set(v___x_363_, 1, v_k_598_);
lean_ctor_set(v___x_363_, 0, v___x_603_);
v___x_609_ = v___x_363_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_610_, 3, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_610_, 4, v___x_607_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
}
}
}
else
{
lean_object* v_r_620_; 
v_r_620_ = lean_ctor_get(v_impl_506_, 4);
lean_inc(v_r_620_);
if (lean_obj_tag(v_r_620_) == 0)
{
lean_object* v_k_621_; lean_object* v_v_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_633_; 
v_k_621_ = lean_ctor_get(v_impl_506_, 1);
v_v_622_ = lean_ctor_get(v_impl_506_, 2);
v_isSharedCheck_633_ = !lean_is_exclusive(v_impl_506_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; 
v_unused_634_ = lean_ctor_get(v_impl_506_, 4);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_impl_506_, 3);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_impl_506_, 0);
lean_dec(v_unused_636_);
v___x_624_ = v_impl_506_;
v_isShared_625_ = v_isSharedCheck_633_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_v_622_);
lean_inc(v_k_621_);
lean_dec(v_impl_506_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_633_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_626_; lean_object* v___x_628_; 
v___x_626_ = lean_unsigned_to_nat(3u);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v_l_591_);
lean_ctor_set(v___x_624_, 2, v_v_359_);
lean_ctor_set(v___x_624_, 1, v_k_358_);
lean_ctor_set(v___x_624_, 0, v___x_507_);
v___x_628_ = v___x_624_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_l_591_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_l_591_);
v___x_628_ = v_reuseFailAlloc_632_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
lean_object* v___x_630_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v_r_620_);
lean_ctor_set(v___x_363_, 3, v___x_628_);
lean_ctor_set(v___x_363_, 2, v_v_622_);
lean_ctor_set(v___x_363_, 1, v_k_621_);
lean_ctor_set(v___x_363_, 0, v___x_626_);
v___x_630_ = v___x_363_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_626_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_k_621_);
lean_ctor_set(v_reuseFailAlloc_631_, 2, v_v_622_);
lean_ctor_set(v_reuseFailAlloc_631_, 3, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_631_, 4, v_r_620_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
else
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = lean_unsigned_to_nat(2u);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 4, v_impl_506_);
lean_ctor_set(v___x_363_, 3, v_r_620_);
lean_ctor_set(v___x_363_, 0, v___x_637_);
v___x_639_ = v___x_363_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_637_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_k_358_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v_v_359_);
lean_ctor_set(v_reuseFailAlloc_640_, 3, v_r_620_);
lean_ctor_set(v_reuseFailAlloc_640_, 4, v_impl_506_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_642_ = lean_unsigned_to_nat(1u);
v___x_643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_643_, 0, v___x_642_);
lean_ctor_set(v___x_643_, 1, v_k_354_);
lean_ctor_set(v___x_643_, 2, v_v_355_);
lean_ctor_set(v___x_643_, 3, v_t_356_);
lean_ctor_set(v___x_643_, 4, v_t_356_);
return v___x_643_;
}
}
}
static lean_object* _init_l_Lake_LeanExe_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_644_ = lean_box(1);
v___x_645_ = l_Lake_LeanExe_defaultFacetConfig;
v___x_646_ = l_Lake_LeanExe_defaultFacet;
v___x_647_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(v___x_646_, v___x_645_, v___x_644_);
return v___x_647_;
}
}
static lean_object* _init_l_Lake_LeanExe_initFacetConfigs___closed__1(void){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_648_ = lean_obj_once(&l_Lake_LeanExe_initFacetConfigs___closed__0, &l_Lake_LeanExe_initFacetConfigs___closed__0_once, _init_l_Lake_LeanExe_initFacetConfigs___closed__0);
v___x_649_ = l_Lake_LeanExe_exeFacetConfig;
v___x_650_ = l_Lake_LeanExe_exeFacet;
v___x_651_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(v___x_650_, v___x_649_, v___x_648_);
return v___x_651_;
}
}
static lean_object* _init_l_Lake_LeanExe_initFacetConfigs(void){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = lean_obj_once(&l_Lake_LeanExe_initFacetConfigs___closed__1, &l_Lake_LeanExe_initFacetConfigs___closed__1_once, _init_l_Lake_LeanExe_initFacetConfigs___closed__1);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0(lean_object* v_00_u03b2_653_, lean_object* v_k_654_, lean_object* v_v_655_, lean_object* v_t_656_, lean_object* v_hl_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanExe_initFacetConfigs_spec__0___redArg(v_k_654_, v_v_655_, v_t_656_);
return v___x_658_;
}
}
lean_object* runtime_initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Target_Fetch(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Common(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Executable(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Target_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_LeanExe_exeFacetConfig = _init_l_Lake_LeanExe_exeFacetConfig();
lean_mark_persistent(l_Lake_LeanExe_exeFacetConfig);
l_Lake_LeanExe_defaultFacetConfig = _init_l_Lake_LeanExe_defaultFacetConfig();
lean_mark_persistent(l_Lake_LeanExe_defaultFacetConfig);
l_Lake_LeanExe_initFacetConfigs = _init_l_Lake_LeanExe_initFacetConfigs();
lean_mark_persistent(l_Lake_LeanExe_initFacetConfigs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Executable(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* initialize_Lake_Build_Target_Fetch(uint8_t builtin);
lean_object* initialize_Lake_Build_Common(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Executable(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Target_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Executable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Executable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Executable(builtin);
}
#ifdef __cplusplus
}
#endif
