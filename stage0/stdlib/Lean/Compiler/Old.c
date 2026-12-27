// Lean compiler output
// Module: Lean.Compiler.Old
// Imports: public import Lean.Environment import Init.Data.String.TakeDrop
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
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
static const lean_string_object l_Lean_Compiler_mkEagerLambdaLiftingName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "_elambda_"};
static const lean_object* l_Lean_Compiler_mkEagerLambdaLiftingName___closed__0 = (const lean_object*)&l_Lean_Compiler_mkEagerLambdaLiftingName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_mkEagerLambdaLiftingName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_mkEagerLambdaLiftingName___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_isEagerLambdaLiftingName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_elambda"};
static const lean_object* l_Lean_Compiler_isEagerLambdaLiftingName___closed__0 = (const lean_object*)&l_Lean_Compiler_isEagerLambdaLiftingName___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Compiler_isEagerLambdaLiftingName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_isEagerLambdaLiftingName___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_getDeclNamesForCodeGen_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_getDeclNamesForCodeGen_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_getDeclNamesForCodeGen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_getDeclNamesForCodeGen___closed__0 = (const lean_object*)&l_Lean_Compiler_getDeclNamesForCodeGen___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_getDeclNamesForCodeGen(lean_object*);
static const lean_ctor_object l_Lean_Compiler_checkIsDefinition___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_checkIsDefinition___closed__0 = (const lean_object*)&l_Lean_Compiler_checkIsDefinition___closed__0_value;
static const lean_string_object l_Lean_Compiler_checkIsDefinition___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Declaration `"};
static const lean_object* l_Lean_Compiler_checkIsDefinition___closed__1 = (const lean_object*)&l_Lean_Compiler_checkIsDefinition___closed__1_value;
static const lean_string_object l_Lean_Compiler_checkIsDefinition___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` is not a definition"};
static const lean_object* l_Lean_Compiler_checkIsDefinition___closed__2 = (const lean_object*)&l_Lean_Compiler_checkIsDefinition___closed__2_value;
static const lean_string_object l_Lean_Compiler_checkIsDefinition___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Unknown declaration `"};
static const lean_object* l_Lean_Compiler_checkIsDefinition___closed__3 = (const lean_object*)&l_Lean_Compiler_checkIsDefinition___closed__3_value;
static const lean_string_object l_Lean_Compiler_checkIsDefinition___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Compiler_checkIsDefinition___closed__4 = (const lean_object*)&l_Lean_Compiler_checkIsDefinition___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_checkIsDefinition(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_checkIsDefinition___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_mkUnsafeRecName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_unsafe_rec"};
static const lean_object* l_Lean_Compiler_mkUnsafeRecName___closed__0 = (const lean_object*)&l_Lean_Compiler_mkUnsafeRecName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_mkUnsafeRecName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_isUnsafeRecName_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_isUnsafeRecName_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_mkEagerLambdaLiftingName(lean_object* v_n_2_, lean_object* v_idx_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_4_ = ((lean_object*)(l_Lean_Compiler_mkEagerLambdaLiftingName___closed__0));
v___x_5_ = l_Nat_reprFast(v_idx_3_);
v___x_6_ = lean_string_append(v___x_4_, v___x_5_);
lean_dec_ref(v___x_5_);
v___x_7_ = l_Lean_Name_str___override(v_n_2_, v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_mkEagerLambdaLiftingName___boxed(lean_object* v_n_8_, lean_object* v_idx_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Compiler_mkEagerLambdaLiftingName(v_n_8_, v_idx_9_);
lean_dec(v_idx_9_);
return v_res_10_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_isEagerLambdaLiftingName(lean_object* v_x_12_){
_start:
{
switch(lean_obj_tag(v_x_12_))
{
case 1:
{
lean_object* v_pre_13_; lean_object* v_str_14_; lean_object* v___x_15_; lean_object* v___x_16_; uint8_t v___x_17_; 
v_pre_13_ = lean_ctor_get(v_x_12_, 0);
v_str_14_ = lean_ctor_get(v_x_12_, 1);
v___x_15_ = lean_string_utf8_byte_size(v_str_14_);
v___x_16_ = lean_unsigned_to_nat(8u);
v___x_17_ = lean_nat_dec_le(v___x_16_, v___x_15_);
if (v___x_17_ == 0)
{
v_x_12_ = v_pre_13_;
goto _start;
}
else
{
lean_object* v___x_19_; lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_19_ = ((lean_object*)(l_Lean_Compiler_isEagerLambdaLiftingName___closed__0));
v___x_20_ = lean_unsigned_to_nat(0u);
v___x_21_ = lean_string_memcmp(v_str_14_, v___x_19_, v___x_20_, v___x_20_, v___x_16_);
if (v___x_21_ == 0)
{
v_x_12_ = v_pre_13_;
goto _start;
}
else
{
return v___x_21_;
}
}
}
case 2:
{
lean_object* v_pre_23_; 
v_pre_23_ = lean_ctor_get(v_x_12_, 0);
v_x_12_ = v_pre_23_;
goto _start;
}
default: 
{
uint8_t v___x_25_; 
v___x_25_ = 0;
return v___x_25_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_isEagerLambdaLiftingName___boxed(lean_object* v_x_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l_Lean_Compiler_isEagerLambdaLiftingName(v_x_26_);
lean_dec(v_x_26_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_getDeclNamesForCodeGen_spec__0(size_t v_sz_29_, size_t v_i_30_, lean_object* v_bs_31_){
_start:
{
uint8_t v___x_32_; 
v___x_32_ = lean_usize_dec_lt(v_i_30_, v_sz_29_);
if (v___x_32_ == 0)
{
return v_bs_31_;
}
else
{
lean_object* v_v_33_; lean_object* v_toConstantVal_34_; lean_object* v_name_35_; lean_object* v___x_36_; lean_object* v_bs_x27_37_; size_t v___x_38_; size_t v___x_39_; lean_object* v___x_40_; 
v_v_33_ = lean_array_uget_borrowed(v_bs_31_, v_i_30_);
v_toConstantVal_34_ = lean_ctor_get(v_v_33_, 0);
v_name_35_ = lean_ctor_get(v_toConstantVal_34_, 0);
lean_inc(v_name_35_);
v___x_36_ = lean_unsigned_to_nat(0u);
v_bs_x27_37_ = lean_array_uset(v_bs_31_, v_i_30_, v___x_36_);
v___x_38_ = ((size_t)1ULL);
v___x_39_ = lean_usize_add(v_i_30_, v___x_38_);
v___x_40_ = lean_array_uset(v_bs_x27_37_, v_i_30_, v_name_35_);
v_i_30_ = v___x_39_;
v_bs_31_ = v___x_40_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_getDeclNamesForCodeGen_spec__0___boxed(lean_object* v_sz_42_, lean_object* v_i_43_, lean_object* v_bs_44_){
_start:
{
size_t v_sz_boxed_45_; size_t v_i_boxed_46_; lean_object* v_res_47_; 
v_sz_boxed_45_ = lean_unbox_usize(v_sz_42_);
lean_dec(v_sz_42_);
v_i_boxed_46_ = lean_unbox_usize(v_i_43_);
lean_dec(v_i_43_);
v_res_47_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_getDeclNamesForCodeGen_spec__0(v_sz_boxed_45_, v_i_boxed_46_, v_bs_44_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_getDeclNamesForCodeGen(lean_object* v_x_50_){
_start:
{
switch(lean_obj_tag(v_x_50_))
{
case 1:
{
lean_object* v_val_51_; lean_object* v_toConstantVal_52_; lean_object* v_name_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v_val_51_ = lean_ctor_get(v_x_50_, 0);
lean_inc_ref(v_val_51_);
lean_dec_ref_known(v_x_50_, 1);
v_toConstantVal_52_ = lean_ctor_get(v_val_51_, 0);
lean_inc_ref(v_toConstantVal_52_);
lean_dec_ref(v_val_51_);
v_name_53_ = lean_ctor_get(v_toConstantVal_52_, 0);
lean_inc(v_name_53_);
lean_dec_ref(v_toConstantVal_52_);
v___x_54_ = lean_unsigned_to_nat(1u);
v___x_55_ = lean_mk_empty_array_with_capacity(v___x_54_);
v___x_56_ = lean_array_push(v___x_55_, v_name_53_);
return v___x_56_;
}
case 3:
{
lean_object* v_val_57_; lean_object* v_toConstantVal_58_; lean_object* v_name_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v_val_57_ = lean_ctor_get(v_x_50_, 0);
lean_inc_ref(v_val_57_);
lean_dec_ref_known(v_x_50_, 1);
v_toConstantVal_58_ = lean_ctor_get(v_val_57_, 0);
lean_inc_ref(v_toConstantVal_58_);
lean_dec_ref(v_val_57_);
v_name_59_ = lean_ctor_get(v_toConstantVal_58_, 0);
lean_inc(v_name_59_);
lean_dec_ref(v_toConstantVal_58_);
v___x_60_ = lean_unsigned_to_nat(1u);
v___x_61_ = lean_mk_empty_array_with_capacity(v___x_60_);
v___x_62_ = lean_array_push(v___x_61_, v_name_59_);
return v___x_62_;
}
case 0:
{
lean_object* v_val_63_; lean_object* v_toConstantVal_64_; lean_object* v_name_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v_val_63_ = lean_ctor_get(v_x_50_, 0);
lean_inc_ref(v_val_63_);
lean_dec_ref_known(v_x_50_, 1);
v_toConstantVal_64_ = lean_ctor_get(v_val_63_, 0);
lean_inc_ref(v_toConstantVal_64_);
lean_dec_ref(v_val_63_);
v_name_65_ = lean_ctor_get(v_toConstantVal_64_, 0);
lean_inc(v_name_65_);
lean_dec_ref(v_toConstantVal_64_);
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = lean_mk_empty_array_with_capacity(v___x_66_);
v___x_68_ = lean_array_push(v___x_67_, v_name_65_);
return v___x_68_;
}
case 5:
{
lean_object* v_defns_69_; lean_object* v___x_70_; size_t v_sz_71_; size_t v___x_72_; lean_object* v___x_73_; 
v_defns_69_ = lean_ctor_get(v_x_50_, 0);
lean_inc(v_defns_69_);
lean_dec_ref_known(v_x_50_, 1);
v___x_70_ = lean_array_mk(v_defns_69_);
v_sz_71_ = lean_array_size(v___x_70_);
v___x_72_ = ((size_t)0ULL);
v___x_73_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_getDeclNamesForCodeGen_spec__0(v_sz_71_, v___x_72_, v___x_70_);
return v___x_73_;
}
default: 
{
lean_object* v___x_74_; 
lean_dec(v_x_50_);
v___x_74_ = ((lean_object*)(l_Lean_Compiler_getDeclNamesForCodeGen___closed__0));
return v___x_74_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_checkIsDefinition(lean_object* v_env_81_, lean_object* v_n_82_){
_start:
{
uint8_t v___x_85_; lean_object* v___x_86_; 
v___x_85_ = 0;
v___x_86_ = l_Lean_Environment_findAsync_x3f(v_env_81_, v_n_82_, v___x_85_);
if (lean_obj_tag(v___x_86_) == 1)
{
lean_object* v_val_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_101_; 
v_val_87_ = lean_ctor_get(v___x_86_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v___x_86_);
if (v_isSharedCheck_101_ == 0)
{
v___x_89_ = v___x_86_;
v_isShared_90_ = v_isSharedCheck_101_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_val_87_);
lean_dec(v___x_86_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_101_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
uint8_t v_kind_91_; 
v_kind_91_ = lean_ctor_get_uint8(v_val_87_, sizeof(void*)*3);
lean_dec(v_val_87_);
switch(v_kind_91_)
{
case 0:
{
lean_del_object(v___x_89_);
lean_dec(v_n_82_);
goto v___jp_83_;
}
case 3:
{
lean_del_object(v___x_89_);
lean_dec(v_n_82_);
goto v___jp_83_;
}
default: 
{
lean_object* v___x_92_; uint8_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_99_; 
v___x_92_ = ((lean_object*)(l_Lean_Compiler_checkIsDefinition___closed__1));
v___x_93_ = 1;
v___x_94_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_82_, v___x_93_);
v___x_95_ = lean_string_append(v___x_92_, v___x_94_);
lean_dec_ref(v___x_94_);
v___x_96_ = ((lean_object*)(l_Lean_Compiler_checkIsDefinition___closed__2));
v___x_97_ = lean_string_append(v___x_95_, v___x_96_);
if (v_isShared_90_ == 0)
{
lean_ctor_set_tag(v___x_89_, 0);
lean_ctor_set(v___x_89_, 0, v___x_97_);
v___x_99_ = v___x_89_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_97_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
}
}
}
else
{
lean_object* v___x_102_; uint8_t v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
lean_dec(v___x_86_);
v___x_102_ = ((lean_object*)(l_Lean_Compiler_checkIsDefinition___closed__3));
v___x_103_ = 1;
v___x_104_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_82_, v___x_103_);
v___x_105_ = lean_string_append(v___x_102_, v___x_104_);
lean_dec_ref(v___x_104_);
v___x_106_ = ((lean_object*)(l_Lean_Compiler_checkIsDefinition___closed__4));
v___x_107_ = lean_string_append(v___x_105_, v___x_106_);
v___x_108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
return v___x_108_;
}
v___jp_83_:
{
lean_object* v___x_84_; 
v___x_84_ = ((lean_object*)(l_Lean_Compiler_checkIsDefinition___closed__0));
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_checkIsDefinition___boxed(lean_object* v_env_109_, lean_object* v_n_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_Compiler_checkIsDefinition(v_env_109_, v_n_110_);
lean_dec_ref(v_env_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_mkUnsafeRecName(lean_object* v_declName_113_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = ((lean_object*)(l_Lean_Compiler_mkUnsafeRecName___closed__0));
v___x_115_ = l_Lean_Name_str___override(v_declName_113_, v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_isUnsafeRecName_x3f(lean_object* v_x_116_){
_start:
{
if (lean_obj_tag(v_x_116_) == 1)
{
lean_object* v_pre_117_; lean_object* v_str_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v_pre_117_ = lean_ctor_get(v_x_116_, 0);
v_str_118_ = lean_ctor_get(v_x_116_, 1);
v___x_119_ = ((lean_object*)(l_Lean_Compiler_mkUnsafeRecName___closed__0));
v___x_120_ = lean_string_dec_eq(v_str_118_, v___x_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; 
v___x_121_ = lean_box(0);
return v___x_121_;
}
else
{
lean_object* v___x_122_; 
lean_inc(v_pre_117_);
v___x_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_122_, 0, v_pre_117_);
return v___x_122_;
}
}
else
{
lean_object* v___x_123_; 
v___x_123_ = lean_box(0);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_isUnsafeRecName_x3f___boxed(lean_object* v_x_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l_Lean_Compiler_isUnsafeRecName_x3f(v_x_124_);
lean_dec(v_x_124_);
return v_res_125_;
}
}
lean_object* runtime_initialize_Lean_Environment(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_Old(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_Old(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Environment(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_Old(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Old(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_Old(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_Old(builtin);
}
#ifdef __cplusplus
}
#endif
