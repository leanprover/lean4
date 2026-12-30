// Lean compiler output
// Module: Lake.Build.InputFile
// Imports: public import Lake.Config.FacetConfig import Lake.Build.Job import Lake.Build.Common import Lake.Build.Infos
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
lean_object* l_Lake_mkRelPathString(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* l_Lake_inputDir(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lake_InputDir_keyword;
extern lean_object* l_Lake_InputDir_defaultFacet;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lake_instDataKindFilePath;
lean_object* l_Lake_inputBinFile___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_inputTextFile___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_InputFile_keyword;
extern lean_object* l_Lake_InputFile_defaultFacet;
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_InputFile_defaultFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_InputFile_defaultFacetConfig___closed__0 = (const lean_object*)&l_Lake_InputFile_defaultFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_InputFile_defaultFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_InputFile_defaultFacetConfig___closed__1 = (const lean_object*)&l_Lake_InputFile_defaultFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_InputFile_defaultFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_InputFile_defaultFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_InputFile_defaultFacetConfig;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_InputFile_initFacetConfigs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_InputFile_initFacetConfigs___closed__0;
LEAN_EXPORT lean_object* l_Lake_InputFile_initFacetConfigs;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__0 = (const lean_object*)&l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__1;
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___closed__0 = (const lean_object*)&l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_InputDir_defaultFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_InputDir_defaultFacetConfig___closed__0 = (const lean_object*)&l_Lake_InputDir_defaultFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_InputDir_defaultFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_InputDir_defaultFacetConfig___closed__1 = (const lean_object*)&l_Lake_InputDir_defaultFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_InputDir_defaultFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_InputDir_defaultFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_InputDir_defaultFacetConfig;
static lean_once_cell_t l_Lake_InputDir_initFacetConfigs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_InputDir_initFacetConfigs___closed__0;
LEAN_EXPORT lean_object* l_Lake_InputDir_initFacetConfigs;
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___lam__0(uint8_t v_text_1_, lean_object* v___x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___y_11_; 
if (v_text_1_ == 0)
{
lean_object* v___x_13_; 
v___x_13_ = l_Lake_inputBinFile___redArg(v___x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_);
v___y_11_ = v___x_13_;
goto v___jp_10_;
}
else
{
lean_object* v___x_14_; 
v___x_14_ = l_Lake_inputTextFile___redArg(v___x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_);
v___y_11_ = v___x_14_;
goto v___jp_10_;
}
v___jp_10_:
{
lean_object* v___x_12_; 
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v___y_11_);
lean_ctor_set(v___x_12_, 1, v___y_8_);
return v___x_12_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___lam__0___boxed(lean_object* v_text_15_, lean_object* v___x_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_){
_start:
{
uint8_t v_text_boxed_24_; lean_object* v_res_25_; 
v_text_boxed_24_ = lean_unbox(v_text_15_);
v_res_25_ = l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___lam__0(v_text_boxed_24_, v___x_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_);
lean_dec_ref(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec(v___y_18_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch(lean_object* v_t_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_pkg_34_; lean_object* v_config_35_; lean_object* v_name_36_; lean_object* v_dir_37_; lean_object* v_path_38_; uint8_t v_text_39_; lean_object* v___x_40_; uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___f_45_; uint8_t v___x_46_; lean_object* v___x_47_; 
v_pkg_34_ = lean_ctor_get(v_t_26_, 0);
lean_inc_ref(v_pkg_34_);
v_config_35_ = lean_ctor_get(v_t_26_, 2);
lean_inc(v_config_35_);
v_name_36_ = lean_ctor_get(v_t_26_, 1);
lean_inc(v_name_36_);
lean_dec_ref(v_t_26_);
v_dir_37_ = lean_ctor_get(v_pkg_34_, 4);
lean_inc_ref(v_dir_37_);
lean_dec_ref(v_pkg_34_);
v_path_38_ = lean_ctor_get(v_config_35_, 0);
lean_inc_ref(v_path_38_);
v_text_39_ = lean_ctor_get_uint8(v_config_35_, sizeof(void*)*1);
lean_dec(v_config_35_);
v___x_40_ = l_Lake_instDataKindFilePath;
v___x_41_ = 1;
v___x_42_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_36_, v___x_41_);
v___x_43_ = l_Lake_joinRelative(v_dir_37_, v_path_38_);
v___x_44_ = lean_box(v_text_39_);
v___f_45_ = lean_alloc_closure((void*)(l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___lam__0___boxed), 9, 2);
lean_closure_set(v___f_45_, 0, v___x_44_);
lean_closure_set(v___f_45_, 1, v___x_43_);
v___x_46_ = 0;
v___x_47_ = l_Lake_ensureJob___redArg(v___x_40_, v___f_45_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_);
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_72_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_a_49_ = lean_ctor_get(v___x_47_, 1);
v_isSharedCheck_72_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_72_ == 0)
{
v___x_51_ = v___x_47_;
v_isShared_52_ = v_isSharedCheck_72_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_72_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v_task_53_; lean_object* v_kind_54_; lean_object* v___x_56_; uint8_t v_isShared_57_; uint8_t v_isSharedCheck_70_; 
v_task_53_ = lean_ctor_get(v_a_48_, 0);
v_kind_54_ = lean_ctor_get(v_a_48_, 1);
v_isSharedCheck_70_ = !lean_is_exclusive(v_a_48_);
if (v_isSharedCheck_70_ == 0)
{
lean_object* v_unused_71_; 
v_unused_71_ = lean_ctor_get(v_a_48_, 2);
lean_dec(v_unused_71_);
v___x_56_ = v_a_48_;
v_isShared_57_ = v_isSharedCheck_70_;
goto v_resetjp_55_;
}
else
{
lean_inc(v_kind_54_);
lean_inc(v_task_53_);
lean_dec(v_a_48_);
v___x_56_ = lean_box(0);
v_isShared_57_ = v_isSharedCheck_70_;
goto v_resetjp_55_;
}
v_resetjp_55_:
{
lean_object* v_registeredJobs_58_; lean_object* v_job_60_; 
v_registeredJobs_58_ = lean_ctor_get(v_a_31_, 4);
if (v_isShared_57_ == 0)
{
lean_ctor_set(v___x_56_, 2, v___x_42_);
v_job_60_ = v___x_56_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v_task_53_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v_kind_54_);
lean_ctor_set(v_reuseFailAlloc_69_, 2, v___x_42_);
v_job_60_ = v_reuseFailAlloc_69_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_67_; 
lean_ctor_set_uint8(v_job_60_, sizeof(void*)*3, v___x_46_);
v___x_61_ = lean_st_ref_take(v_registeredJobs_58_);
lean_inc_ref(v_job_60_);
v___x_62_ = l_Lake_Job_toOpaque___redArg(v_job_60_);
v___x_63_ = lean_array_push(v___x_61_, v___x_62_);
v___x_64_ = lean_st_ref_put(v_registeredJobs_58_, v___x_63_);
v___x_65_ = l_Lake_Job_renew___redArg(v_job_60_);
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 0, v___x_65_);
v___x_67_ = v___x_51_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v___x_65_);
lean_ctor_set(v_reuseFailAlloc_68_, 1, v_a_49_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_42_);
return v___x_47_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch___boxed(lean_object* v_t_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l___private_Lake_Build_InputFile_0__Lake_InputFile_recFetch(v_t_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec_ref(v_a_77_);
lean_dec(v_a_76_);
lean_dec(v_a_75_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0(uint8_t v_fmt_82_, lean_object* v_a_83_){
_start:
{
if (v_fmt_82_ == 0)
{
return v_a_83_;
}
else
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_84_ = l_Lake_mkRelPathString(v_a_83_);
v___x_85_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
v___x_86_ = l_Lean_Json_compress(v___x_85_);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0___boxed(lean_object* v_fmt_87_, lean_object* v_a_88_){
_start:
{
uint8_t v_fmt_boxed_89_; lean_object* v_res_90_; 
v_fmt_boxed_89_ = lean_unbox(v_fmt_87_);
v_res_90_ = l_Lake_formatQuery___at___00Lake_InputFile_defaultFacetConfig_spec__0(v_fmt_boxed_89_, v_a_88_);
return v_res_90_;
}
}
static lean_object* _init_l_Lake_InputFile_defaultFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_93_; uint8_t v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___f_93_ = ((lean_object*)(l_Lake_InputFile_defaultFacetConfig___closed__0));
v___x_94_ = 1;
v___x_95_ = l_Lake_instDataKindFilePath;
v___x_96_ = ((lean_object*)(l_Lake_InputFile_defaultFacetConfig___closed__1));
v___x_97_ = l_Lake_InputFile_keyword;
v___x_98_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_96_);
lean_ctor_set(v___x_98_, 2, v___x_95_);
lean_ctor_set(v___x_98_, 3, v___f_93_);
lean_ctor_set_uint8(v___x_98_, sizeof(void*)*4, v___x_94_);
lean_ctor_set_uint8(v___x_98_, sizeof(void*)*4 + 1, v___x_94_);
return v___x_98_;
}
}
static lean_object* _init_l_Lake_InputFile_defaultFacetConfig(void){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = lean_obj_once(&l_Lake_InputFile_defaultFacetConfig___closed__2, &l_Lake_InputFile_defaultFacetConfig___closed__2_once, _init_l_Lake_InputFile_defaultFacetConfig___closed__2);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(lean_object* v_k_100_, lean_object* v_v_101_, lean_object* v_t_102_){
_start:
{
if (!lean_is_scalar(v_t_102_))
{
lean_object* v_size_103_; lean_object* v_k_104_; lean_object* v_v_105_; lean_object* v_l_106_; lean_object* v_r_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_369_; 
v_size_103_ = lean_ctor_get(v_t_102_, 0);
v_k_104_ = lean_ctor_get(v_t_102_, 1);
v_v_105_ = lean_ctor_get(v_t_102_, 2);
v_l_106_ = lean_ctor_get(v_t_102_, 3);
v_r_107_ = lean_ctor_get(v_t_102_, 4);
v_isSharedCheck_369_ = !lean_is_exclusive(v_t_102_);
if (v_isSharedCheck_369_ == 0)
{
v___x_109_ = v_t_102_;
v_isShared_110_ = v_isSharedCheck_369_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_r_107_);
lean_inc(v_l_106_);
lean_inc(v_v_105_);
lean_inc(v_k_104_);
lean_inc(v_size_103_);
lean_dec(v_t_102_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_369_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
uint8_t v___x_111_; 
v___x_111_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_100_, v_k_104_);
switch(v___x_111_)
{
case 0:
{
lean_object* v_impl_112_; lean_object* v___x_113_; 
lean_dec(v_size_103_);
v_impl_112_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(v_k_100_, v_v_101_, v_l_106_);
v___x_113_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_107_))
{
lean_object* v_size_114_; lean_object* v_size_115_; lean_object* v_k_116_; lean_object* v_v_117_; lean_object* v_l_118_; lean_object* v_r_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_size_114_ = lean_ctor_get(v_r_107_, 0);
v_size_115_ = lean_ctor_get(v_impl_112_, 0);
v_k_116_ = lean_ctor_get(v_impl_112_, 1);
v_v_117_ = lean_ctor_get(v_impl_112_, 2);
v_l_118_ = lean_ctor_get(v_impl_112_, 3);
v_r_119_ = lean_ctor_get(v_impl_112_, 4);
lean_inc(v_r_119_);
v___x_120_ = lean_unsigned_to_nat(3u);
v___x_121_ = lean_nat_mul(v___x_120_, v_size_114_);
v___x_122_ = lean_nat_dec_lt(v___x_121_, v_size_115_);
lean_dec(v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_126_; 
lean_dec(v_r_119_);
v___x_123_ = lean_nat_add(v___x_113_, v_size_115_);
v___x_124_ = lean_nat_add(v___x_123_, v_size_114_);
lean_dec(v___x_123_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 3, v_impl_112_);
lean_ctor_set(v___x_109_, 0, v___x_124_);
v___x_126_ = v___x_109_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_127_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_127_, 3, v_impl_112_);
lean_ctor_set(v_reuseFailAlloc_127_, 4, v_r_107_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
return v___x_126_;
}
}
else
{
lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_184_; 
lean_inc(v_l_118_);
lean_inc(v_v_117_);
lean_inc(v_k_116_);
lean_inc(v_size_115_);
v_isSharedCheck_184_ = !lean_is_exclusive(v_impl_112_);
if (v_isSharedCheck_184_ == 0)
{
lean_object* v_unused_185_; lean_object* v_unused_186_; lean_object* v_unused_187_; lean_object* v_unused_188_; lean_object* v_unused_189_; 
v_unused_185_ = lean_ctor_get(v_impl_112_, 4);
lean_dec(v_unused_185_);
v_unused_186_ = lean_ctor_get(v_impl_112_, 3);
lean_dec(v_unused_186_);
v_unused_187_ = lean_ctor_get(v_impl_112_, 2);
lean_dec(v_unused_187_);
v_unused_188_ = lean_ctor_get(v_impl_112_, 1);
lean_dec(v_unused_188_);
v_unused_189_ = lean_ctor_get(v_impl_112_, 0);
lean_dec(v_unused_189_);
v___x_129_ = v_impl_112_;
v_isShared_130_ = v_isSharedCheck_184_;
goto v_resetjp_128_;
}
else
{
lean_dec(v_impl_112_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_184_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
lean_object* v_size_131_; lean_object* v_size_132_; lean_object* v_k_133_; lean_object* v_v_134_; lean_object* v_l_135_; lean_object* v_r_136_; lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v_size_131_ = lean_ctor_get(v_l_118_, 0);
v_size_132_ = lean_ctor_get(v_r_119_, 0);
v_k_133_ = lean_ctor_get(v_r_119_, 1);
v_v_134_ = lean_ctor_get(v_r_119_, 2);
v_l_135_ = lean_ctor_get(v_r_119_, 3);
v_r_136_ = lean_ctor_get(v_r_119_, 4);
v___x_137_ = lean_unsigned_to_nat(2u);
v___x_138_ = lean_nat_mul(v___x_137_, v_size_131_);
v___x_139_ = lean_nat_dec_lt(v_size_132_, v___x_138_);
lean_dec(v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_168_; 
lean_inc(v_r_136_);
lean_inc(v_l_135_);
lean_inc(v_v_134_);
lean_inc(v_k_133_);
v_isSharedCheck_168_ = !lean_is_exclusive(v_r_119_);
if (v_isSharedCheck_168_ == 0)
{
lean_object* v_unused_169_; lean_object* v_unused_170_; lean_object* v_unused_171_; lean_object* v_unused_172_; lean_object* v_unused_173_; 
v_unused_169_ = lean_ctor_get(v_r_119_, 4);
lean_dec(v_unused_169_);
v_unused_170_ = lean_ctor_get(v_r_119_, 3);
lean_dec(v_unused_170_);
v_unused_171_ = lean_ctor_get(v_r_119_, 2);
lean_dec(v_unused_171_);
v_unused_172_ = lean_ctor_get(v_r_119_, 1);
lean_dec(v_unused_172_);
v_unused_173_ = lean_ctor_get(v_r_119_, 0);
lean_dec(v_unused_173_);
v___x_141_ = v_r_119_;
v_isShared_142_ = v_isSharedCheck_168_;
goto v_resetjp_140_;
}
else
{
lean_dec(v_r_119_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_168_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___y_146_; lean_object* v___y_147_; lean_object* v___y_148_; lean_object* v___x_156_; lean_object* v___y_158_; 
v___x_143_ = lean_nat_add(v___x_113_, v_size_115_);
lean_dec(v_size_115_);
v___x_144_ = lean_nat_add(v___x_143_, v_size_114_);
lean_dec(v___x_143_);
v___x_156_ = lean_nat_add(v___x_113_, v_size_131_);
if (!lean_is_scalar(v_l_135_))
{
lean_object* v_size_166_; 
v_size_166_ = lean_ctor_get(v_l_135_, 0);
lean_inc(v_size_166_);
v___y_158_ = v_size_166_;
goto v___jp_157_;
}
else
{
lean_object* v___x_167_; 
v___x_167_ = lean_unsigned_to_nat(0u);
v___y_158_ = v___x_167_;
goto v___jp_157_;
}
v___jp_145_:
{
lean_object* v___x_149_; lean_object* v___x_151_; 
v___x_149_ = lean_nat_add(v___y_147_, v___y_148_);
lean_dec(v___y_148_);
lean_dec(v___y_147_);
if (v_isShared_142_ == 0)
{
lean_ctor_set(v___x_141_, 4, v_r_107_);
lean_ctor_set(v___x_141_, 3, v_r_136_);
lean_ctor_set(v___x_141_, 2, v_v_105_);
lean_ctor_set(v___x_141_, 1, v_k_104_);
lean_ctor_set(v___x_141_, 0, v___x_149_);
v___x_151_ = v___x_141_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_155_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_155_, 3, v_r_136_);
lean_ctor_set(v_reuseFailAlloc_155_, 4, v_r_107_);
v___x_151_ = v_reuseFailAlloc_155_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
lean_object* v___x_153_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v___x_151_);
lean_ctor_set(v___x_129_, 3, v___y_146_);
lean_ctor_set(v___x_129_, 2, v_v_134_);
lean_ctor_set(v___x_129_, 1, v_k_133_);
lean_ctor_set(v___x_129_, 0, v___x_144_);
v___x_153_ = v___x_129_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_k_133_);
lean_ctor_set(v_reuseFailAlloc_154_, 2, v_v_134_);
lean_ctor_set(v_reuseFailAlloc_154_, 3, v___y_146_);
lean_ctor_set(v_reuseFailAlloc_154_, 4, v___x_151_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
v___jp_157_:
{
lean_object* v___x_159_; lean_object* v___x_161_; 
v___x_159_ = lean_nat_add(v___x_156_, v___y_158_);
lean_dec(v___y_158_);
lean_dec(v___x_156_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_l_135_);
lean_ctor_set(v___x_109_, 3, v_l_118_);
lean_ctor_set(v___x_109_, 2, v_v_117_);
lean_ctor_set(v___x_109_, 1, v_k_116_);
lean_ctor_set(v___x_109_, 0, v___x_159_);
v___x_161_ = v___x_109_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_k_116_);
lean_ctor_set(v_reuseFailAlloc_165_, 2, v_v_117_);
lean_ctor_set(v_reuseFailAlloc_165_, 3, v_l_118_);
lean_ctor_set(v_reuseFailAlloc_165_, 4, v_l_135_);
v___x_161_ = v_reuseFailAlloc_165_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_162_; 
v___x_162_ = lean_nat_add(v___x_113_, v_size_114_);
if (!lean_is_scalar(v_r_136_))
{
lean_object* v_size_163_; 
v_size_163_ = lean_ctor_get(v_r_136_, 0);
lean_inc(v_size_163_);
v___y_146_ = v___x_161_;
v___y_147_ = v___x_162_;
v___y_148_ = v_size_163_;
goto v___jp_145_;
}
else
{
lean_object* v___x_164_; 
v___x_164_ = lean_unsigned_to_nat(0u);
v___y_146_ = v___x_161_;
v___y_147_ = v___x_162_;
v___y_148_ = v___x_164_;
goto v___jp_145_;
}
}
}
}
}
else
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_179_; 
v___x_174_ = lean_nat_add(v___x_113_, v_size_115_);
lean_dec(v_size_115_);
v___x_175_ = lean_nat_add(v___x_174_, v_size_114_);
lean_dec(v___x_174_);
v___x_176_ = lean_nat_add(v___x_113_, v_size_114_);
v___x_177_ = lean_nat_add(v___x_176_, v_size_132_);
lean_dec(v___x_176_);
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 4, v_r_107_);
lean_ctor_set(v___x_129_, 3, v_r_119_);
lean_ctor_set(v___x_129_, 2, v_v_105_);
lean_ctor_set(v___x_129_, 1, v_k_104_);
lean_ctor_set(v___x_129_, 0, v___x_177_);
v___x_179_ = v___x_129_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_177_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_183_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_183_, 3, v_r_119_);
lean_ctor_set(v_reuseFailAlloc_183_, 4, v_r_107_);
v___x_179_ = v_reuseFailAlloc_183_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v___x_181_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v___x_179_);
lean_ctor_set(v___x_109_, 3, v_l_118_);
lean_ctor_set(v___x_109_, 2, v_v_117_);
lean_ctor_set(v___x_109_, 1, v_k_116_);
lean_ctor_set(v___x_109_, 0, v___x_175_);
v___x_181_ = v___x_109_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_k_116_);
lean_ctor_set(v_reuseFailAlloc_182_, 2, v_v_117_);
lean_ctor_set(v_reuseFailAlloc_182_, 3, v_l_118_);
lean_ctor_set(v_reuseFailAlloc_182_, 4, v___x_179_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
}
}
}
else
{
lean_object* v_l_190_; 
v_l_190_ = lean_ctor_get(v_impl_112_, 3);
if (!lean_is_scalar(v_l_190_))
{
lean_object* v_r_191_; lean_object* v_k_192_; lean_object* v_v_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_204_; 
lean_inc_ref(v_l_190_);
v_r_191_ = lean_ctor_get(v_impl_112_, 4);
v_k_192_ = lean_ctor_get(v_impl_112_, 1);
v_v_193_ = lean_ctor_get(v_impl_112_, 2);
v_isSharedCheck_204_ = !lean_is_exclusive(v_impl_112_);
if (v_isSharedCheck_204_ == 0)
{
lean_object* v_unused_205_; lean_object* v_unused_206_; 
v_unused_205_ = lean_ctor_get(v_impl_112_, 3);
lean_dec(v_unused_205_);
v_unused_206_ = lean_ctor_get(v_impl_112_, 0);
lean_dec(v_unused_206_);
v___x_195_ = v_impl_112_;
v_isShared_196_ = v_isSharedCheck_204_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_r_191_);
lean_inc(v_v_193_);
lean_inc(v_k_192_);
lean_dec(v_impl_112_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_204_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_197_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_191_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 3, v_r_191_);
lean_ctor_set(v___x_195_, 2, v_v_105_);
lean_ctor_set(v___x_195_, 1, v_k_104_);
lean_ctor_set(v___x_195_, 0, v___x_113_);
v___x_199_ = v___x_195_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_r_191_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_r_191_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v___x_199_);
lean_ctor_set(v___x_109_, 3, v_l_190_);
lean_ctor_set(v___x_109_, 2, v_v_193_);
lean_ctor_set(v___x_109_, 1, v_k_192_);
lean_ctor_set(v___x_109_, 0, v___x_197_);
v___x_201_ = v___x_109_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_202_, 3, v_l_190_);
lean_ctor_set(v_reuseFailAlloc_202_, 4, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
}
else
{
lean_object* v_r_207_; 
v_r_207_ = lean_ctor_get(v_impl_112_, 4);
lean_inc(v_r_207_);
if (!lean_is_scalar(v_r_207_))
{
lean_object* v_k_208_; lean_object* v_v_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_232_; 
lean_inc(v_l_190_);
v_k_208_ = lean_ctor_get(v_impl_112_, 1);
v_v_209_ = lean_ctor_get(v_impl_112_, 2);
v_isSharedCheck_232_ = !lean_is_exclusive(v_impl_112_);
if (v_isSharedCheck_232_ == 0)
{
lean_object* v_unused_233_; lean_object* v_unused_234_; lean_object* v_unused_235_; 
v_unused_233_ = lean_ctor_get(v_impl_112_, 4);
lean_dec(v_unused_233_);
v_unused_234_ = lean_ctor_get(v_impl_112_, 3);
lean_dec(v_unused_234_);
v_unused_235_ = lean_ctor_get(v_impl_112_, 0);
lean_dec(v_unused_235_);
v___x_211_ = v_impl_112_;
v_isShared_212_ = v_isSharedCheck_232_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_v_209_);
lean_inc(v_k_208_);
lean_dec(v_impl_112_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_232_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v_k_213_; lean_object* v_v_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_228_; 
v_k_213_ = lean_ctor_get(v_r_207_, 1);
v_v_214_ = lean_ctor_get(v_r_207_, 2);
v_isSharedCheck_228_ = !lean_is_exclusive(v_r_207_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; lean_object* v_unused_230_; lean_object* v_unused_231_; 
v_unused_229_ = lean_ctor_get(v_r_207_, 4);
lean_dec(v_unused_229_);
v_unused_230_ = lean_ctor_get(v_r_207_, 3);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_r_207_, 0);
lean_dec(v_unused_231_);
v___x_216_ = v_r_207_;
v_isShared_217_ = v_isSharedCheck_228_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_v_214_);
lean_inc(v_k_213_);
lean_dec(v_r_207_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_228_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; lean_object* v___x_220_; 
v___x_218_ = lean_unsigned_to_nat(3u);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 4, v_l_190_);
lean_ctor_set(v___x_216_, 3, v_l_190_);
lean_ctor_set(v___x_216_, 2, v_v_209_);
lean_ctor_set(v___x_216_, 1, v_k_208_);
lean_ctor_set(v___x_216_, 0, v___x_113_);
v___x_220_ = v___x_216_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_227_, 3, v_l_190_);
lean_ctor_set(v_reuseFailAlloc_227_, 4, v_l_190_);
v___x_220_ = v_reuseFailAlloc_227_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
lean_object* v___x_222_; 
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 4, v_l_190_);
lean_ctor_set(v___x_211_, 2, v_v_105_);
lean_ctor_set(v___x_211_, 1, v_k_104_);
lean_ctor_set(v___x_211_, 0, v___x_113_);
v___x_222_ = v___x_211_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_226_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_226_, 3, v_l_190_);
lean_ctor_set(v_reuseFailAlloc_226_, 4, v_l_190_);
v___x_222_ = v_reuseFailAlloc_226_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_224_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v___x_222_);
lean_ctor_set(v___x_109_, 3, v___x_220_);
lean_ctor_set(v___x_109_, 2, v_v_214_);
lean_ctor_set(v___x_109_, 1, v_k_213_);
lean_ctor_set(v___x_109_, 0, v___x_218_);
v___x_224_ = v___x_109_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v___x_218_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_k_213_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_v_214_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v___x_222_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
}
}
else
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = lean_unsigned_to_nat(2u);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_r_207_);
lean_ctor_set(v___x_109_, 3, v_impl_112_);
lean_ctor_set(v___x_109_, 0, v___x_236_);
v___x_238_ = v___x_109_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_239_, 3, v_impl_112_);
lean_ctor_set(v_reuseFailAlloc_239_, 4, v_r_207_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
}
}
case 1:
{
lean_object* v___x_241_; 
lean_dec(v_v_105_);
lean_dec(v_k_104_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 2, v_v_101_);
lean_ctor_set(v___x_109_, 1, v_k_100_);
v___x_241_ = v___x_109_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_size_103_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_k_100_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_v_101_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v_l_106_);
lean_ctor_set(v_reuseFailAlloc_242_, 4, v_r_107_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
case 2:
{
lean_object* v_impl_243_; lean_object* v___x_244_; 
lean_dec(v_size_103_);
v_impl_243_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(v_k_100_, v_v_101_, v_r_107_);
v___x_244_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_106_))
{
lean_object* v_size_245_; lean_object* v_size_246_; lean_object* v_k_247_; lean_object* v_v_248_; lean_object* v_l_249_; lean_object* v_r_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v_size_245_ = lean_ctor_get(v_l_106_, 0);
v_size_246_ = lean_ctor_get(v_impl_243_, 0);
v_k_247_ = lean_ctor_get(v_impl_243_, 1);
v_v_248_ = lean_ctor_get(v_impl_243_, 2);
v_l_249_ = lean_ctor_get(v_impl_243_, 3);
lean_inc(v_l_249_);
v_r_250_ = lean_ctor_get(v_impl_243_, 4);
v___x_251_ = lean_unsigned_to_nat(3u);
v___x_252_ = lean_nat_mul(v___x_251_, v_size_245_);
v___x_253_ = lean_nat_dec_lt(v___x_252_, v_size_246_);
lean_dec(v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_257_; 
lean_dec(v_l_249_);
v___x_254_ = lean_nat_add(v___x_244_, v_size_245_);
v___x_255_ = lean_nat_add(v___x_254_, v_size_246_);
lean_dec(v___x_254_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_impl_243_);
lean_ctor_set(v___x_109_, 0, v___x_255_);
v___x_257_ = v___x_109_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v_l_106_);
lean_ctor_set(v_reuseFailAlloc_258_, 4, v_impl_243_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
else
{
lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_313_; 
lean_inc(v_r_250_);
lean_inc(v_v_248_);
lean_inc(v_k_247_);
lean_inc(v_size_246_);
v_isSharedCheck_313_ = !lean_is_exclusive(v_impl_243_);
if (v_isSharedCheck_313_ == 0)
{
lean_object* v_unused_314_; lean_object* v_unused_315_; lean_object* v_unused_316_; lean_object* v_unused_317_; lean_object* v_unused_318_; 
v_unused_314_ = lean_ctor_get(v_impl_243_, 4);
lean_dec(v_unused_314_);
v_unused_315_ = lean_ctor_get(v_impl_243_, 3);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_impl_243_, 2);
lean_dec(v_unused_316_);
v_unused_317_ = lean_ctor_get(v_impl_243_, 1);
lean_dec(v_unused_317_);
v_unused_318_ = lean_ctor_get(v_impl_243_, 0);
lean_dec(v_unused_318_);
v___x_260_ = v_impl_243_;
v_isShared_261_ = v_isSharedCheck_313_;
goto v_resetjp_259_;
}
else
{
lean_dec(v_impl_243_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_313_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v_size_262_; lean_object* v_k_263_; lean_object* v_v_264_; lean_object* v_l_265_; lean_object* v_r_266_; lean_object* v_size_267_; lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v_size_262_ = lean_ctor_get(v_l_249_, 0);
v_k_263_ = lean_ctor_get(v_l_249_, 1);
v_v_264_ = lean_ctor_get(v_l_249_, 2);
v_l_265_ = lean_ctor_get(v_l_249_, 3);
v_r_266_ = lean_ctor_get(v_l_249_, 4);
v_size_267_ = lean_ctor_get(v_r_250_, 0);
v___x_268_ = lean_unsigned_to_nat(2u);
v___x_269_ = lean_nat_mul(v___x_268_, v_size_267_);
v___x_270_ = lean_nat_dec_lt(v_size_262_, v___x_269_);
lean_dec(v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_298_; 
lean_inc(v_r_266_);
lean_inc(v_l_265_);
lean_inc(v_v_264_);
lean_inc(v_k_263_);
v_isSharedCheck_298_ = !lean_is_exclusive(v_l_249_);
if (v_isSharedCheck_298_ == 0)
{
lean_object* v_unused_299_; lean_object* v_unused_300_; lean_object* v_unused_301_; lean_object* v_unused_302_; lean_object* v_unused_303_; 
v_unused_299_ = lean_ctor_get(v_l_249_, 4);
lean_dec(v_unused_299_);
v_unused_300_ = lean_ctor_get(v_l_249_, 3);
lean_dec(v_unused_300_);
v_unused_301_ = lean_ctor_get(v_l_249_, 2);
lean_dec(v_unused_301_);
v_unused_302_ = lean_ctor_get(v_l_249_, 1);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_l_249_, 0);
lean_dec(v_unused_303_);
v___x_272_ = v_l_249_;
v_isShared_273_ = v_isSharedCheck_298_;
goto v_resetjp_271_;
}
else
{
lean_dec(v_l_249_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_298_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_288_; 
v___x_274_ = lean_nat_add(v___x_244_, v_size_245_);
v___x_275_ = lean_nat_add(v___x_274_, v_size_246_);
lean_dec(v_size_246_);
if (!lean_is_scalar(v_l_265_))
{
lean_object* v_size_296_; 
v_size_296_ = lean_ctor_get(v_l_265_, 0);
lean_inc(v_size_296_);
v___y_288_ = v_size_296_;
goto v___jp_287_;
}
else
{
lean_object* v___x_297_; 
v___x_297_ = lean_unsigned_to_nat(0u);
v___y_288_ = v___x_297_;
goto v___jp_287_;
}
v___jp_276_:
{
lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_280_ = lean_nat_add(v___y_278_, v___y_279_);
lean_dec(v___y_279_);
lean_dec(v___y_278_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 4, v_r_250_);
lean_ctor_set(v___x_272_, 3, v_r_266_);
lean_ctor_set(v___x_272_, 2, v_v_248_);
lean_ctor_set(v___x_272_, 1, v_k_247_);
lean_ctor_set(v___x_272_, 0, v___x_280_);
v___x_282_ = v___x_272_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_k_247_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v_v_248_);
lean_ctor_set(v_reuseFailAlloc_286_, 3, v_r_266_);
lean_ctor_set(v_reuseFailAlloc_286_, 4, v_r_250_);
v___x_282_ = v_reuseFailAlloc_286_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
lean_object* v___x_284_; 
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 4, v___x_282_);
lean_ctor_set(v___x_260_, 3, v___y_277_);
lean_ctor_set(v___x_260_, 2, v_v_264_);
lean_ctor_set(v___x_260_, 1, v_k_263_);
lean_ctor_set(v___x_260_, 0, v___x_275_);
v___x_284_ = v___x_260_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_275_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_k_263_);
lean_ctor_set(v_reuseFailAlloc_285_, 2, v_v_264_);
lean_ctor_set(v_reuseFailAlloc_285_, 3, v___y_277_);
lean_ctor_set(v_reuseFailAlloc_285_, 4, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
v___jp_287_:
{
lean_object* v___x_289_; lean_object* v___x_291_; 
v___x_289_ = lean_nat_add(v___x_274_, v___y_288_);
lean_dec(v___y_288_);
lean_dec(v___x_274_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_l_265_);
lean_ctor_set(v___x_109_, 0, v___x_289_);
v___x_291_ = v___x_109_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_289_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_295_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_295_, 3, v_l_106_);
lean_ctor_set(v_reuseFailAlloc_295_, 4, v_l_265_);
v___x_291_ = v_reuseFailAlloc_295_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
lean_object* v___x_292_; 
v___x_292_ = lean_nat_add(v___x_244_, v_size_267_);
if (!lean_is_scalar(v_r_266_))
{
lean_object* v_size_293_; 
v_size_293_ = lean_ctor_get(v_r_266_, 0);
lean_inc(v_size_293_);
v___y_277_ = v___x_291_;
v___y_278_ = v___x_292_;
v___y_279_ = v_size_293_;
goto v___jp_276_;
}
else
{
lean_object* v___x_294_; 
v___x_294_ = lean_unsigned_to_nat(0u);
v___y_277_ = v___x_291_;
v___y_278_ = v___x_292_;
v___y_279_ = v___x_294_;
goto v___jp_276_;
}
}
}
}
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_304_ = lean_nat_add(v___x_244_, v_size_245_);
v___x_305_ = lean_nat_add(v___x_304_, v_size_246_);
lean_dec(v_size_246_);
v___x_306_ = lean_nat_add(v___x_304_, v_size_262_);
lean_dec(v___x_304_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 4, v_l_249_);
lean_ctor_set(v___x_260_, 3, v_l_106_);
lean_ctor_set(v___x_260_, 2, v_v_105_);
lean_ctor_set(v___x_260_, 1, v_k_104_);
lean_ctor_set(v___x_260_, 0, v___x_306_);
v___x_308_ = v___x_260_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_312_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_312_, 3, v_l_106_);
lean_ctor_set(v_reuseFailAlloc_312_, 4, v_l_249_);
v___x_308_ = v_reuseFailAlloc_312_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
lean_object* v___x_310_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_r_250_);
lean_ctor_set(v___x_109_, 3, v___x_308_);
lean_ctor_set(v___x_109_, 2, v_v_248_);
lean_ctor_set(v___x_109_, 1, v_k_247_);
lean_ctor_set(v___x_109_, 0, v___x_305_);
v___x_310_ = v___x_109_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_305_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v_k_247_);
lean_ctor_set(v_reuseFailAlloc_311_, 2, v_v_248_);
lean_ctor_set(v_reuseFailAlloc_311_, 3, v___x_308_);
lean_ctor_set(v_reuseFailAlloc_311_, 4, v_r_250_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
}
}
}
else
{
lean_object* v_l_319_; 
v_l_319_ = lean_ctor_get(v_impl_243_, 3);
lean_inc(v_l_319_);
if (!lean_is_scalar(v_l_319_))
{
lean_object* v_r_320_; lean_object* v_k_321_; lean_object* v_v_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_345_; 
v_r_320_ = lean_ctor_get(v_impl_243_, 4);
v_k_321_ = lean_ctor_get(v_impl_243_, 1);
v_v_322_ = lean_ctor_get(v_impl_243_, 2);
v_isSharedCheck_345_ = !lean_is_exclusive(v_impl_243_);
if (v_isSharedCheck_345_ == 0)
{
lean_object* v_unused_346_; lean_object* v_unused_347_; 
v_unused_346_ = lean_ctor_get(v_impl_243_, 3);
lean_dec(v_unused_346_);
v_unused_347_ = lean_ctor_get(v_impl_243_, 0);
lean_dec(v_unused_347_);
v___x_324_ = v_impl_243_;
v_isShared_325_ = v_isSharedCheck_345_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_r_320_);
lean_inc(v_v_322_);
lean_inc(v_k_321_);
lean_dec(v_impl_243_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_345_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v_k_326_; lean_object* v_v_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_341_; 
v_k_326_ = lean_ctor_get(v_l_319_, 1);
v_v_327_ = lean_ctor_get(v_l_319_, 2);
v_isSharedCheck_341_ = !lean_is_exclusive(v_l_319_);
if (v_isSharedCheck_341_ == 0)
{
lean_object* v_unused_342_; lean_object* v_unused_343_; lean_object* v_unused_344_; 
v_unused_342_ = lean_ctor_get(v_l_319_, 4);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_l_319_, 3);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v_l_319_, 0);
lean_dec(v_unused_344_);
v___x_329_ = v_l_319_;
v_isShared_330_ = v_isSharedCheck_341_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_v_327_);
lean_inc(v_k_326_);
lean_dec(v_l_319_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_341_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_333_; 
v___x_331_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_320_, 2);
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 4, v_r_320_);
lean_ctor_set(v___x_329_, 3, v_r_320_);
lean_ctor_set(v___x_329_, 2, v_v_105_);
lean_ctor_set(v___x_329_, 1, v_k_104_);
lean_ctor_set(v___x_329_, 0, v___x_244_);
v___x_333_ = v___x_329_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_340_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_340_, 3, v_r_320_);
lean_ctor_set(v_reuseFailAlloc_340_, 4, v_r_320_);
v___x_333_ = v_reuseFailAlloc_340_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_335_; 
lean_inc(v_r_320_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 3, v_r_320_);
lean_ctor_set(v___x_324_, 0, v___x_244_);
v___x_335_ = v___x_324_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_k_321_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_v_322_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v_r_320_);
lean_ctor_set(v_reuseFailAlloc_339_, 4, v_r_320_);
v___x_335_ = v_reuseFailAlloc_339_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_337_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v___x_335_);
lean_ctor_set(v___x_109_, 3, v___x_333_);
lean_ctor_set(v___x_109_, 2, v_v_327_);
lean_ctor_set(v___x_109_, 1, v_k_326_);
lean_ctor_set(v___x_109_, 0, v___x_331_);
v___x_337_ = v___x_109_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_331_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_k_326_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_v_327_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_338_, 4, v___x_335_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
}
}
}
}
else
{
lean_object* v_r_348_; 
v_r_348_ = lean_ctor_get(v_impl_243_, 4);
lean_inc(v_r_348_);
if (!lean_is_scalar(v_r_348_))
{
lean_object* v_k_349_; lean_object* v_v_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_361_; 
v_k_349_ = lean_ctor_get(v_impl_243_, 1);
v_v_350_ = lean_ctor_get(v_impl_243_, 2);
v_isSharedCheck_361_ = !lean_is_exclusive(v_impl_243_);
if (v_isSharedCheck_361_ == 0)
{
lean_object* v_unused_362_; lean_object* v_unused_363_; lean_object* v_unused_364_; 
v_unused_362_ = lean_ctor_get(v_impl_243_, 4);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_impl_243_, 3);
lean_dec(v_unused_363_);
v_unused_364_ = lean_ctor_get(v_impl_243_, 0);
lean_dec(v_unused_364_);
v___x_352_ = v_impl_243_;
v_isShared_353_ = v_isSharedCheck_361_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_v_350_);
lean_inc(v_k_349_);
lean_dec(v_impl_243_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_361_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v___x_356_; 
v___x_354_ = lean_unsigned_to_nat(3u);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 4, v_l_319_);
lean_ctor_set(v___x_352_, 2, v_v_105_);
lean_ctor_set(v___x_352_, 1, v_k_104_);
lean_ctor_set(v___x_352_, 0, v___x_244_);
v___x_356_ = v___x_352_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v_l_319_);
lean_ctor_set(v_reuseFailAlloc_360_, 4, v_l_319_);
v___x_356_ = v_reuseFailAlloc_360_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_358_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_r_348_);
lean_ctor_set(v___x_109_, 3, v___x_356_);
lean_ctor_set(v___x_109_, 2, v_v_350_);
lean_ctor_set(v___x_109_, 1, v_k_349_);
lean_ctor_set(v___x_109_, 0, v___x_354_);
v___x_358_ = v___x_109_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_354_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_k_349_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_v_350_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_359_, 4, v_r_348_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
else
{
lean_object* v___x_365_; lean_object* v___x_367_; 
v___x_365_ = lean_unsigned_to_nat(2u);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 4, v_impl_243_);
lean_ctor_set(v___x_109_, 3, v_r_348_);
lean_ctor_set(v___x_109_, 0, v___x_365_);
v___x_367_ = v___x_109_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_365_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_k_104_);
lean_ctor_set(v_reuseFailAlloc_368_, 2, v_v_105_);
lean_ctor_set(v_reuseFailAlloc_368_, 3, v_r_348_);
lean_ctor_set(v_reuseFailAlloc_368_, 4, v_impl_243_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_370_ = lean_unsigned_to_nat(1u);
v___x_371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
lean_ctor_set(v___x_371_, 1, v_k_100_);
lean_ctor_set(v___x_371_, 2, v_v_101_);
lean_ctor_set(v___x_371_, 3, v_t_102_);
lean_ctor_set(v___x_371_, 4, v_t_102_);
return v___x_371_;
}
}
}
static lean_object* _init_l_Lake_InputFile_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_372_ = lean_box(1);
v___x_373_ = l_Lake_InputFile_defaultFacetConfig;
v___x_374_ = l_Lake_InputFile_defaultFacet;
v___x_375_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(v___x_374_, v___x_373_, v___x_372_);
return v___x_375_;
}
}
static lean_object* _init_l_Lake_InputFile_initFacetConfigs(void){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = lean_obj_once(&l_Lake_InputFile_initFacetConfigs___closed__0, &l_Lake_InputFile_initFacetConfigs___closed__0_once, _init_l_Lake_InputFile_initFacetConfigs___closed__0);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0(lean_object* v_00_u03b2_377_, lean_object* v_k_378_, lean_object* v_v_379_, lean_object* v_t_380_, lean_object* v_hl_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(v_k_378_, v_v_379_, v_t_380_);
return v___x_382_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__0(lean_object* v_filter_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_filter_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v_filter_385_ = lean_ctor_get(v_filter_383_, 0);
lean_inc_ref(v_filter_385_);
lean_dec_ref(v_filter_383_);
v___x_386_ = lean_apply_1(v_filter_385_, v___y_384_);
v___x_387_ = lean_unbox(v___x_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__0___boxed(lean_object* v_filter_388_, lean_object* v___y_389_){
_start:
{
uint8_t v_res_390_; lean_object* v_r_391_; 
v_res_390_ = l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__0(v_filter_388_, v___y_389_);
v_r_391_ = lean_box(v_res_390_);
return v_r_391_;
}
}
static lean_object* _init_l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__1(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_393_ = ((lean_object*)(l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__0));
v___x_394_ = l_Lake_BuildTrace_nil(v___x_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1(lean_object* v___x_395_, uint8_t v_text_396_, lean_object* v___f_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_obj_once(&l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__1, &l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__1_once, _init_l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___closed__1);
v___x_406_ = l_Lake_inputDir(v___x_395_, v_text_396_, v___f_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___x_405_);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v___y_403_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___boxed(lean_object* v___x_408_, lean_object* v_text_409_, lean_object* v___f_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_){
_start:
{
uint8_t v_text_boxed_418_; lean_object* v_res_419_; 
v_text_boxed_418_ = lean_unbox(v_text_409_);
v_res_419_ = l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1(v___x_408_, v_text_boxed_418_, v___f_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec(v___y_412_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch(lean_object* v_t_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_pkg_428_; lean_object* v_config_429_; lean_object* v_name_430_; lean_object* v_dir_431_; lean_object* v_path_432_; uint8_t v_text_433_; lean_object* v_filter_434_; lean_object* v___x_435_; uint8_t v___x_436_; lean_object* v___x_437_; lean_object* v___f_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___f_441_; uint8_t v___x_442_; lean_object* v___x_443_; 
v_pkg_428_ = lean_ctor_get(v_t_420_, 0);
lean_inc_ref(v_pkg_428_);
v_config_429_ = lean_ctor_get(v_t_420_, 2);
lean_inc(v_config_429_);
v_name_430_ = lean_ctor_get(v_t_420_, 1);
lean_inc(v_name_430_);
lean_dec_ref(v_t_420_);
v_dir_431_ = lean_ctor_get(v_pkg_428_, 4);
lean_inc_ref(v_dir_431_);
lean_dec_ref(v_pkg_428_);
v_path_432_ = lean_ctor_get(v_config_429_, 0);
lean_inc_ref(v_path_432_);
v_text_433_ = lean_ctor_get_uint8(v_config_429_, sizeof(void*)*2);
v_filter_434_ = lean_ctor_get(v_config_429_, 1);
lean_inc_ref(v_filter_434_);
lean_dec(v_config_429_);
v___x_435_ = lean_box(0);
v___x_436_ = 1;
v___x_437_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_430_, v___x_436_);
v___f_438_ = lean_alloc_closure((void*)(l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__0___boxed), 2, 1);
lean_closure_set(v___f_438_, 0, v_filter_434_);
v___x_439_ = l_Lake_joinRelative(v_dir_431_, v_path_432_);
v___x_440_ = lean_box(v_text_433_);
v___f_441_ = lean_alloc_closure((void*)(l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___lam__1___boxed), 10, 3);
lean_closure_set(v___f_441_, 0, v___x_439_);
lean_closure_set(v___f_441_, 1, v___x_440_);
lean_closure_set(v___f_441_, 2, v___f_438_);
v___x_442_ = 0;
v___x_443_ = l_Lake_ensureJob___redArg(v___x_435_, v___f_441_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v_a_444_; lean_object* v_a_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_468_; 
v_a_444_ = lean_ctor_get(v___x_443_, 0);
v_a_445_ = lean_ctor_get(v___x_443_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_468_ == 0)
{
v___x_447_ = v___x_443_;
v_isShared_448_ = v_isSharedCheck_468_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_a_445_);
lean_inc(v_a_444_);
lean_dec(v___x_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_468_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v_task_449_; lean_object* v_kind_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_466_; 
v_task_449_ = lean_ctor_get(v_a_444_, 0);
v_kind_450_ = lean_ctor_get(v_a_444_, 1);
v_isSharedCheck_466_ = !lean_is_exclusive(v_a_444_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; 
v_unused_467_ = lean_ctor_get(v_a_444_, 2);
lean_dec(v_unused_467_);
v___x_452_ = v_a_444_;
v_isShared_453_ = v_isSharedCheck_466_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_kind_450_);
lean_inc(v_task_449_);
lean_dec(v_a_444_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_466_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v_registeredJobs_454_; lean_object* v_job_456_; 
v_registeredJobs_454_ = lean_ctor_get(v_a_425_, 4);
if (v_isShared_453_ == 0)
{
lean_ctor_set(v___x_452_, 2, v___x_437_);
v_job_456_ = v___x_452_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_task_449_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_kind_450_);
lean_ctor_set(v_reuseFailAlloc_465_, 2, v___x_437_);
v_job_456_ = v_reuseFailAlloc_465_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_463_; 
lean_ctor_set_uint8(v_job_456_, sizeof(void*)*3, v___x_442_);
v___x_457_ = lean_st_ref_take(v_registeredJobs_454_);
lean_inc_ref(v_job_456_);
v___x_458_ = l_Lake_Job_toOpaque___redArg(v_job_456_);
v___x_459_ = lean_array_push(v___x_457_, v___x_458_);
v___x_460_ = lean_st_ref_put(v_registeredJobs_454_, v___x_459_);
v___x_461_ = l_Lake_Job_renew___redArg(v_job_456_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v___x_461_);
v___x_463_ = v___x_447_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_461_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_a_445_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_437_);
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch___boxed(lean_object* v_t_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l___private_Lake_Build_InputFile_0__Lake_InputDir_recFetch(v_t_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec(v_a_472_);
lean_dec(v_a_471_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1_spec__2(size_t v_sz_478_, size_t v_i_479_, lean_object* v_bs_480_){
_start:
{
uint8_t v___x_481_; 
v___x_481_ = lean_usize_dec_lt(v_i_479_, v_sz_478_);
if (v___x_481_ == 0)
{
return v_bs_480_;
}
else
{
lean_object* v_v_482_; lean_object* v___x_483_; lean_object* v_bs_x27_484_; lean_object* v___x_485_; lean_object* v___x_486_; size_t v___x_487_; size_t v___x_488_; lean_object* v___x_489_; 
v_v_482_ = lean_array_uget(v_bs_480_, v_i_479_);
v___x_483_ = lean_unsigned_to_nat(0u);
v_bs_x27_484_ = lean_array_uset(v_bs_480_, v_i_479_, v___x_483_);
v___x_485_ = l_Lake_mkRelPathString(v_v_482_);
v___x_486_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
v___x_487_ = ((size_t)1ULL);
v___x_488_ = lean_usize_add(v_i_479_, v___x_487_);
v___x_489_ = lean_array_uset(v_bs_x27_484_, v_i_479_, v___x_486_);
v_i_479_ = v___x_488_;
v_bs_480_ = v___x_489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object* v_sz_491_, lean_object* v_i_492_, lean_object* v_bs_493_){
_start:
{
size_t v_sz_boxed_494_; size_t v_i_boxed_495_; lean_object* v_res_496_; 
v_sz_boxed_494_ = lean_unbox_usize(v_sz_491_);
lean_dec(v_sz_491_);
v_i_boxed_495_ = lean_unbox_usize(v_i_492_);
lean_dec(v_i_492_);
v_res_496_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1_spec__2(v_sz_boxed_494_, v_i_boxed_495_, v_bs_493_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1(lean_object* v_a_497_){
_start:
{
size_t v_sz_498_; size_t v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v_sz_498_ = lean_array_size(v_a_497_);
v___x_499_ = ((size_t)0ULL);
v___x_500_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1_spec__2(v_sz_498_, v___x_499_, v_a_497_);
v___x_501_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0(lean_object* v_as_503_, size_t v_i_504_, size_t v_stop_505_, lean_object* v_b_506_){
_start:
{
uint8_t v___x_507_; 
v___x_507_ = lean_usize_dec_eq(v_i_504_, v_stop_505_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; size_t v___x_512_; size_t v___x_513_; 
v___x_508_ = lean_array_uget_borrowed(v_as_503_, v_i_504_);
v___x_509_ = lean_string_append(v_b_506_, v___x_508_);
v___x_510_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0___closed__0));
v___x_511_ = lean_string_append(v___x_509_, v___x_510_);
v___x_512_ = ((size_t)1ULL);
v___x_513_ = lean_usize_add(v_i_504_, v___x_512_);
v_i_504_ = v___x_513_;
v_b_506_ = v___x_511_;
goto _start;
}
else
{
return v_b_506_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0___boxed(lean_object* v_as_515_, lean_object* v_i_516_, lean_object* v_stop_517_, lean_object* v_b_518_){
_start:
{
size_t v_i_boxed_519_; size_t v_stop_boxed_520_; lean_object* v_res_521_; 
v_i_boxed_519_ = lean_unbox_usize(v_i_516_);
lean_dec(v_i_516_);
v_stop_boxed_520_ = lean_unbox_usize(v_stop_517_);
lean_dec(v_stop_517_);
v_res_521_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0(v_as_515_, v_i_boxed_519_, v_stop_boxed_520_, v_b_518_);
lean_dec_ref(v_as_515_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0(uint8_t v_fmt_523_, lean_object* v_a_524_){
_start:
{
lean_object* v___y_526_; 
if (v_fmt_523_ == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_533_ = ((lean_object*)(l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___closed__0));
v___x_534_ = lean_unsigned_to_nat(0u);
v___x_535_ = lean_array_get_size(v_a_524_);
v___x_536_ = lean_nat_dec_lt(v___x_534_, v___x_535_);
if (v___x_536_ == 0)
{
lean_dec_ref(v_a_524_);
v___y_526_ = v___x_533_;
goto v___jp_525_;
}
else
{
size_t v___x_537_; size_t v___x_538_; lean_object* v___x_539_; 
v___x_537_ = ((size_t)0ULL);
v___x_538_ = lean_usize_of_nat(v___x_535_);
v___x_539_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__0(v_a_524_, v___x_537_, v___x_538_, v___x_533_);
lean_dec_ref(v_a_524_);
v___y_526_ = v___x_539_;
goto v___jp_525_;
}
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0_spec__1(v_a_524_);
v___x_541_ = l_Lean_Json_compress(v___x_540_);
return v___x_541_;
}
v___jp_525_:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_527_ = lean_unsigned_to_nat(1u);
v___x_528_ = lean_unsigned_to_nat(0u);
v___x_529_ = lean_string_utf8_byte_size(v___y_526_);
lean_inc_ref(v___y_526_);
v___x_530_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_530_, 0, v___y_526_);
lean_ctor_set(v___x_530_, 1, v___x_528_);
lean_ctor_set(v___x_530_, 2, v___x_529_);
v___x_531_ = l_String_Slice_Pos_prevn(v___x_530_, v___x_529_, v___x_527_);
lean_dec_ref_known(v___x_530_, 3);
v___x_532_ = lean_string_utf8_extract_fast(v___y_526_, v___x_528_, v___x_531_);
lean_dec(v___x_531_);
lean_dec_ref(v___y_526_);
return v___x_532_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0___boxed(lean_object* v_fmt_542_, lean_object* v_a_543_){
_start:
{
uint8_t v_fmt_boxed_544_; lean_object* v_res_545_; 
v_fmt_boxed_544_ = lean_unbox(v_fmt_542_);
v_res_545_ = l_Lake_formatQuery___at___00Lake_InputDir_defaultFacetConfig_spec__0(v_fmt_boxed_544_, v_a_543_);
return v_res_545_;
}
}
static lean_object* _init_l_Lake_InputDir_defaultFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_548_; uint8_t v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___f_548_ = ((lean_object*)(l_Lake_InputDir_defaultFacetConfig___closed__0));
v___x_549_ = 1;
v___x_550_ = lean_box(0);
v___x_551_ = ((lean_object*)(l_Lake_InputDir_defaultFacetConfig___closed__1));
v___x_552_ = l_Lake_InputDir_keyword;
v___x_553_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_553_, 0, v___x_552_);
lean_ctor_set(v___x_553_, 1, v___x_551_);
lean_ctor_set(v___x_553_, 2, v___x_550_);
lean_ctor_set(v___x_553_, 3, v___f_548_);
lean_ctor_set_uint8(v___x_553_, sizeof(void*)*4, v___x_549_);
lean_ctor_set_uint8(v___x_553_, sizeof(void*)*4 + 1, v___x_549_);
return v___x_553_;
}
}
static lean_object* _init_l_Lake_InputDir_defaultFacetConfig(void){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = lean_obj_once(&l_Lake_InputDir_defaultFacetConfig___closed__2, &l_Lake_InputDir_defaultFacetConfig___closed__2_once, _init_l_Lake_InputDir_defaultFacetConfig___closed__2);
return v___x_554_;
}
}
static lean_object* _init_l_Lake_InputDir_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_555_ = lean_box(1);
v___x_556_ = l_Lake_InputDir_defaultFacetConfig;
v___x_557_ = l_Lake_InputDir_defaultFacet;
v___x_558_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_InputFile_initFacetConfigs_spec__0___redArg(v___x_557_, v___x_556_, v___x_555_);
return v___x_558_;
}
}
static lean_object* _init_l_Lake_InputDir_initFacetConfigs(void){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = lean_obj_once(&l_Lake_InputDir_initFacetConfigs___closed__0, &l_Lake_InputDir_initFacetConfigs___closed__0_once, _init_l_Lake_InputDir_initFacetConfigs___closed__0);
return v___x_559_;
}
}
lean_object* runtime_initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Common(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_InputFile(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_InputFile_defaultFacetConfig = _init_l_Lake_InputFile_defaultFacetConfig();
lean_mark_persistent(l_Lake_InputFile_defaultFacetConfig);
l_Lake_InputFile_initFacetConfigs = _init_l_Lake_InputFile_initFacetConfigs();
lean_mark_persistent(l_Lake_InputFile_initFacetConfigs);
l_Lake_InputDir_defaultFacetConfig = _init_l_Lake_InputDir_defaultFacetConfig();
lean_mark_persistent(l_Lake_InputDir_defaultFacetConfig);
l_Lake_InputDir_initFacetConfigs = _init_l_Lake_InputDir_initFacetConfigs();
lean_mark_persistent(l_Lake_InputDir_initFacetConfigs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_InputFile(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* initialize_Lake_Build_Job(uint8_t builtin);
lean_object* initialize_Lake_Build_Common(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_InputFile(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_InputFile(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_InputFile(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_InputFile(builtin);
}
#ifdef __cplusplus
}
#endif
