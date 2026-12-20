// Lean compiler output
// Module: LeanChecker
// Imports: public import Init public meta import Init public import Lean.Replay public import LeanExport.Parse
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
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_get_stdout();
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* lean_stream_of_handle(lean_object*);
lean_object* l_LeanExport_parseStream(lean_object*);
lean_object* l_Lean_mkEmptyEnvironment(uint32_t);
lean_object* lean_elab_environment_to_kernel_env(lean_object*);
lean_object* l_Lean_Kernel_Environment_replay(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00println_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00println_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00println_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_println(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_println___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00checkExport_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00checkExport_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00checkExport_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00checkExport_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00checkExport_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00checkExport_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00checkExport_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00checkExport_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00checkExport_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00checkExport_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00checkExport_spec__0___boxed(lean_object*);
static const lean_string_object l_checkExport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Exactly one export file expected but got: "};
static const lean_object* l_checkExport___closed__0 = (const lean_object*)&l_checkExport___closed__0_value;
static const lean_string_object l_checkExport___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean default kernel rejects the solution: "};
static const lean_object* l_checkExport___closed__1 = (const lean_object*)&l_checkExport___closed__1_value;
static const lean_string_object l_checkExport___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean default kernel accepts the solution"};
static const lean_object* l_checkExport___closed__2 = (const lean_object*)&l_checkExport___closed__2_value;
LEAN_EXPORT lean_object* l_checkExport___boxed__const__1;
LEAN_EXPORT lean_object* l_checkExport___boxed__const__2;
LEAN_EXPORT lean_object* l_checkExport(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_checkExport___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_partition_loop___at___00main_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_List_partition_loop___at___00main_spec__0___closed__0 = (const lean_object*)&l_List_partition_loop___at___00main_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_partition_loop___at___00main_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00main_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00main_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_string_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "--from-export"};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
static const lean_string_object l_main___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "usage: leanchecker [--silent] --from-export FILE"};
static const lean_object* l_main___closed__2 = (const lean_object*)&l_main___closed__2_value;
static const lean_ctor_object l_main___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_main___closed__2_value)}};
static const lean_object* l_main___closed__3 = (const lean_object*)&l_main___closed__3_value;
static const lean_string_object l_main___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "--silent"};
static const lean_object* l_main___closed__4 = (const lean_object*)&l_main___closed__4_value;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(lean_object* v_s_1_){
_start:
{
lean_object* v___x_3_; lean_object* v_putStr_4_; lean_object* v___x_5_; 
v___x_3_ = lean_get_stdout();
v_putStr_4_ = lean_ctor_get(v___x_3_, 4);
lean_inc_ref(v_putStr_4_);
lean_dec_ref(v___x_3_);
v___x_5_ = lean_apply_2(v_putStr_4_, v_s_1_, lean_box(0));
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00println_spec__0_spec__0___boxed(lean_object* v_s_6_, lean_object* v_a_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(v_s_6_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00println_spec__0(lean_object* v_s_9_){
_start:
{
uint32_t v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = 10;
v___x_12_ = lean_string_push(v_s_9_, v___x_11_);
v___x_13_ = l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00println_spec__0___boxed(lean_object* v_s_14_, lean_object* v_a_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_IO_println___at___00println_spec__0(v_s_14_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_println(lean_object* v_msg_17_, uint8_t v_silent_18_){
_start:
{
if (v_silent_18_ == 0)
{
lean_object* v___x_20_; 
v___x_20_ = l_IO_println___at___00println_spec__0(v_msg_17_);
return v___x_20_;
}
else
{
lean_object* v___x_21_; lean_object* v___x_22_; 
lean_dec_ref(v_msg_17_);
v___x_21_ = lean_box(0);
v___x_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_22_, 0, v___x_21_);
return v___x_22_;
}
}
}
LEAN_EXPORT lean_object* l_println___boxed(lean_object* v_msg_23_, lean_object* v_silent_24_, lean_object* v_a_25_){
_start:
{
uint8_t v_silent_boxed_26_; lean_object* v_res_27_; 
v_silent_boxed_26_ = lean_unbox(v_silent_24_);
v_res_27_ = l_println(v_msg_23_, v_silent_boxed_26_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(lean_object* v_x_29_, lean_object* v_x_30_){
_start:
{
if (lean_obj_tag(v_x_30_) == 0)
{
return v_x_29_;
}
else
{
lean_object* v_head_31_; lean_object* v_tail_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v_head_31_ = lean_ctor_get(v_x_30_, 0);
v_tail_32_ = lean_ctor_get(v_x_30_, 1);
v___x_33_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___closed__0));
v___x_34_ = lean_string_append(v_x_29_, v___x_33_);
v___x_35_ = lean_string_append(v___x_34_, v_head_31_);
v_x_29_ = v___x_35_;
v_x_30_ = v_tail_32_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___boxed(lean_object* v_x_37_, lean_object* v_x_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(v_x_37_, v_x_38_);
lean_dec(v_x_38_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00checkExport_spec__0(lean_object* v_x_43_){
_start:
{
if (lean_obj_tag(v_x_43_) == 0)
{
lean_object* v___x_44_; 
v___x_44_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__0));
return v___x_44_;
}
else
{
lean_object* v_tail_45_; 
v_tail_45_ = lean_ctor_get(v_x_43_, 1);
if (lean_obj_tag(v_tail_45_) == 0)
{
lean_object* v_head_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v_head_46_ = lean_ctor_get(v_x_43_, 0);
v___x_47_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__1));
v___x_48_ = lean_string_append(v___x_47_, v_head_46_);
v___x_49_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__2));
v___x_50_ = lean_string_append(v___x_48_, v___x_49_);
return v___x_50_;
}
else
{
lean_object* v_head_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint32_t v___x_55_; lean_object* v___x_56_; 
v_head_51_ = lean_ctor_get(v_x_43_, 0);
v___x_52_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__1));
v___x_53_ = lean_string_append(v___x_52_, v_head_51_);
v___x_54_ = l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(v___x_53_, v_tail_45_);
v___x_55_ = 93;
v___x_56_ = lean_string_push(v___x_54_, v___x_55_);
return v___x_56_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00checkExport_spec__0___boxed(lean_object* v_x_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_List_toString___at___00checkExport_spec__0(v_x_57_);
lean_dec(v_x_57_);
return v_res_58_;
}
}
static lean_object* _init_l_checkExport___boxed__const__1(void){
_start:
{
uint32_t v___x_62_; lean_object* v___x_63_; 
v___x_62_ = 1;
v___x_63_ = lean_box_uint32(v___x_62_);
return v___x_63_;
}
}
static lean_object* _init_l_checkExport___boxed__const__2(void){
_start:
{
uint32_t v___x_64_; lean_object* v___x_65_; 
v___x_64_ = 0;
v___x_65_ = lean_box_uint32(v___x_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_checkExport(lean_object* v_args_66_, uint8_t v_silent_67_){
_start:
{
lean_object* v_a_76_; 
if (lean_obj_tag(v_args_66_) == 1)
{
lean_object* v_tail_98_; 
v_tail_98_ = lean_ctor_get(v_args_66_, 1);
if (lean_obj_tag(v_tail_98_) == 0)
{
lean_object* v_head_99_; uint8_t v___x_100_; lean_object* v___x_101_; 
v_head_99_ = lean_ctor_get(v_args_66_, 0);
v___x_100_ = 0;
v___x_101_ = lean_io_prim_handle_mk(v_head_99_, v___x_100_);
if (lean_obj_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_101_, 1);
v___x_103_ = lean_stream_of_handle(v_a_102_);
v___x_104_ = l_LeanExport_parseStream(v___x_103_);
if (lean_obj_tag(v___x_104_) == 0)
{
lean_object* v_a_105_; uint32_t v___x_106_; lean_object* v___x_107_; 
v_a_105_ = lean_ctor_get(v___x_104_, 0);
lean_inc(v_a_105_);
lean_dec_ref_known(v___x_104_, 1);
v___x_106_ = 0;
v___x_107_ = l_Lean_mkEmptyEnvironment(v___x_106_);
if (lean_obj_tag(v___x_107_) == 0)
{
lean_object* v_a_108_; lean_object* v_constMap_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_a_108_ = lean_ctor_get(v___x_107_, 0);
lean_inc(v_a_108_);
lean_dec_ref_known(v___x_107_, 1);
v_constMap_109_ = lean_ctor_get(v_a_105_, 0);
lean_inc_ref(v_constMap_109_);
lean_dec(v_a_105_);
v___x_110_ = lean_elab_environment_to_kernel_env(v_a_108_);
lean_dec(v_a_108_);
v___x_111_ = l_Lean_Kernel_Environment_replay(v_constMap_109_, v___x_110_);
if (lean_obj_tag(v___x_111_) == 0)
{
lean_object* v___x_112_; lean_object* v___x_113_; 
lean_dec_ref_known(v___x_111_, 1);
v___x_112_ = ((lean_object*)(l_checkExport___closed__2));
v___x_113_ = l_println(v___x_112_, v_silent_67_);
if (lean_obj_tag(v___x_113_) == 0)
{
lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_121_; 
v_isSharedCheck_121_ = !lean_is_exclusive(v___x_113_);
if (v_isSharedCheck_121_ == 0)
{
lean_object* v_unused_122_; 
v_unused_122_ = lean_ctor_get(v___x_113_, 0);
lean_dec(v_unused_122_);
v___x_115_ = v___x_113_;
v_isShared_116_ = v_isSharedCheck_121_;
goto v_resetjp_114_;
}
else
{
lean_dec(v___x_113_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_121_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v___x_117_; lean_object* v___x_119_; 
v___x_117_ = l_checkExport___boxed__const__2;
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 0, v___x_117_);
v___x_119_ = v___x_115_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_117_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
}
else
{
lean_object* v_a_123_; 
v_a_123_ = lean_ctor_get(v___x_113_, 0);
lean_inc(v_a_123_);
lean_dec_ref_known(v___x_113_, 1);
v_a_76_ = v_a_123_;
goto v___jp_75_;
}
}
else
{
lean_object* v_a_124_; 
v_a_124_ = lean_ctor_get(v___x_111_, 0);
lean_inc(v_a_124_);
lean_dec_ref_known(v___x_111_, 1);
v_a_76_ = v_a_124_;
goto v___jp_75_;
}
}
else
{
lean_object* v_a_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_132_; 
lean_dec(v_a_105_);
v_a_125_ = lean_ctor_get(v___x_107_, 0);
v_isSharedCheck_132_ = !lean_is_exclusive(v___x_107_);
if (v_isSharedCheck_132_ == 0)
{
v___x_127_ = v___x_107_;
v_isShared_128_ = v_isSharedCheck_132_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_a_125_);
lean_dec(v___x_107_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_132_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v___x_130_; 
if (v_isShared_128_ == 0)
{
v___x_130_ = v___x_127_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_a_125_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
}
else
{
lean_object* v_a_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_140_; 
v_a_133_ = lean_ctor_get(v___x_104_, 0);
v_isSharedCheck_140_ = !lean_is_exclusive(v___x_104_);
if (v_isSharedCheck_140_ == 0)
{
v___x_135_ = v___x_104_;
v_isShared_136_ = v_isSharedCheck_140_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_a_133_);
lean_dec(v___x_104_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_140_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v___x_138_; 
if (v_isShared_136_ == 0)
{
v___x_138_ = v___x_135_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_a_133_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
}
else
{
lean_object* v_a_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_148_; 
v_a_141_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_148_ == 0)
{
v___x_143_ = v___x_101_;
v_isShared_144_ = v_isSharedCheck_148_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_a_141_);
lean_dec(v___x_101_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_148_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_146_; 
if (v_isShared_144_ == 0)
{
v___x_146_ = v___x_143_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_a_141_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
}
}
else
{
goto v___jp_69_;
}
}
else
{
goto v___jp_69_;
}
v___jp_69_:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_70_ = ((lean_object*)(l_checkExport___closed__0));
v___x_71_ = l_List_toString___at___00checkExport_spec__0(v_args_66_);
v___x_72_ = lean_string_append(v___x_70_, v___x_71_);
lean_dec_ref(v___x_71_);
v___x_73_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
v___x_74_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
return v___x_74_;
}
v___jp_75_:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_77_ = ((lean_object*)(l_checkExport___closed__1));
v___x_78_ = lean_io_error_to_string(v_a_76_);
v___x_79_ = lean_string_append(v___x_77_, v___x_78_);
lean_dec_ref(v___x_78_);
v___x_80_ = l_println(v___x_79_, v_silent_67_);
if (lean_obj_tag(v___x_80_) == 0)
{
lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_88_; 
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_80_);
if (v_isSharedCheck_88_ == 0)
{
lean_object* v_unused_89_; 
v_unused_89_ = lean_ctor_get(v___x_80_, 0);
lean_dec(v_unused_89_);
v___x_82_ = v___x_80_;
v_isShared_83_ = v_isSharedCheck_88_;
goto v_resetjp_81_;
}
else
{
lean_dec(v___x_80_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_88_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
lean_object* v___x_84_; lean_object* v___x_86_; 
v___x_84_ = l_checkExport___boxed__const__1;
if (v_isShared_83_ == 0)
{
lean_ctor_set(v___x_82_, 0, v___x_84_);
v___x_86_ = v___x_82_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_84_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
}
else
{
lean_object* v_a_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_97_; 
v_a_90_ = lean_ctor_get(v___x_80_, 0);
v_isSharedCheck_97_ = !lean_is_exclusive(v___x_80_);
if (v_isSharedCheck_97_ == 0)
{
v___x_92_ = v___x_80_;
v_isShared_93_ = v_isSharedCheck_97_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_a_90_);
lean_dec(v___x_80_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_97_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___x_95_; 
if (v_isShared_93_ == 0)
{
v___x_95_ = v___x_92_;
goto v_reusejp_94_;
}
else
{
lean_object* v_reuseFailAlloc_96_; 
v_reuseFailAlloc_96_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_96_, 0, v_a_90_);
v___x_95_ = v_reuseFailAlloc_96_;
goto v_reusejp_94_;
}
v_reusejp_94_:
{
return v___x_95_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_checkExport___boxed(lean_object* v_args_149_, lean_object* v_silent_150_, lean_object* v_a_151_){
_start:
{
uint8_t v_silent_boxed_152_; lean_object* v_res_153_; 
v_silent_boxed_152_ = lean_unbox(v_silent_150_);
v_res_153_ = l_checkExport(v_args_149_, v_silent_boxed_152_);
lean_dec(v_args_149_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00main_spec__0(lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
if (lean_obj_tag(v_a_155_) == 0)
{
lean_object* v_fst_157_; lean_object* v_snd_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_167_; 
v_fst_157_ = lean_ctor_get(v_a_156_, 0);
v_snd_158_ = lean_ctor_get(v_a_156_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v_a_156_);
if (v_isSharedCheck_167_ == 0)
{
v___x_160_ = v_a_156_;
v_isShared_161_ = v_isSharedCheck_167_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_snd_158_);
lean_inc(v_fst_157_);
lean_dec(v_a_156_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_167_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_165_; 
v___x_162_ = l_List_reverse___redArg(v_fst_157_);
v___x_163_ = l_List_reverse___redArg(v_snd_158_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v___x_163_);
lean_ctor_set(v___x_160_, 0, v___x_162_);
v___x_165_ = v___x_160_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_162_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v___x_163_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
}
else
{
lean_object* v_head_168_; lean_object* v_tail_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_196_; 
v_head_168_ = lean_ctor_get(v_a_155_, 0);
v_tail_169_ = lean_ctor_get(v_a_155_, 1);
v_isSharedCheck_196_ = !lean_is_exclusive(v_a_155_);
if (v_isSharedCheck_196_ == 0)
{
v___x_171_ = v_a_155_;
v_isShared_172_ = v_isSharedCheck_196_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_tail_169_);
lean_inc(v_head_168_);
lean_dec(v_a_155_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_196_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v_fst_173_; lean_object* v_snd_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_195_; 
v_fst_173_ = lean_ctor_get(v_a_156_, 0);
v_snd_174_ = lean_ctor_get(v_a_156_, 1);
v_isSharedCheck_195_ = !lean_is_exclusive(v_a_156_);
if (v_isSharedCheck_195_ == 0)
{
v___x_176_ = v_a_156_;
v_isShared_177_ = v_isSharedCheck_195_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_snd_174_);
lean_inc(v_fst_173_);
lean_dec(v_a_156_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_195_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_186_; lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_186_ = lean_string_utf8_byte_size(v_head_168_);
v___x_187_ = lean_unsigned_to_nat(1u);
v___x_188_ = lean_nat_dec_le(v___x_187_, v___x_186_);
if (v___x_188_ == 0)
{
goto v___jp_178_;
}
else
{
lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_189_ = ((lean_object*)(l_List_partition_loop___at___00main_spec__0___closed__0));
v___x_190_ = lean_unsigned_to_nat(0u);
v___x_191_ = lean_string_memcmp(v_head_168_, v___x_189_, v___x_190_, v___x_190_, v___x_187_);
if (v___x_191_ == 0)
{
goto v___jp_178_;
}
else
{
lean_object* v___x_192_; lean_object* v___x_193_; 
lean_del_object(v___x_176_);
lean_del_object(v___x_171_);
v___x_192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_192_, 0, v_head_168_);
lean_ctor_set(v___x_192_, 1, v_fst_173_);
v___x_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
lean_ctor_set(v___x_193_, 1, v_snd_174_);
v_a_155_ = v_tail_169_;
v_a_156_ = v___x_193_;
goto _start;
}
}
v___jp_178_:
{
lean_object* v___x_180_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v_snd_174_);
v___x_180_ = v___x_171_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v_head_168_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v_snd_174_);
v___x_180_ = v_reuseFailAlloc_185_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
lean_object* v___x_182_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v___x_180_);
v___x_182_ = v___x_176_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v_fst_173_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v___x_180_);
v___x_182_ = v_reuseFailAlloc_184_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
v_a_155_ = v_tail_169_;
v_a_156_ = v___x_182_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00main_spec__1(lean_object* v_a_197_, lean_object* v_x_198_){
_start:
{
if (lean_obj_tag(v_x_198_) == 0)
{
uint8_t v___x_199_; 
v___x_199_ = 0;
return v___x_199_;
}
else
{
lean_object* v_head_200_; lean_object* v_tail_201_; uint8_t v___x_202_; 
v_head_200_ = lean_ctor_get(v_x_198_, 0);
v_tail_201_ = lean_ctor_get(v_x_198_, 1);
v___x_202_ = lean_string_dec_eq(v_a_197_, v_head_200_);
if (v___x_202_ == 0)
{
v_x_198_ = v_tail_201_;
goto _start;
}
else
{
return v___x_202_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00main_spec__1___boxed(lean_object* v_a_204_, lean_object* v_x_205_){
_start:
{
uint8_t v_res_206_; lean_object* v_r_207_; 
v_res_206_ = l_List_elem___at___00main_spec__1(v_a_204_, v_x_205_);
lean_dec(v_x_205_);
lean_dec_ref(v_a_204_);
v_r_207_ = lean_box(v_res_206_);
return v_r_207_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_215_){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v_fst_219_; lean_object* v_snd_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_217_ = ((lean_object*)(l_main___closed__0));
v___x_218_ = l_List_partition_loop___at___00main_spec__0(v_args_215_, v___x_217_);
v_fst_219_ = lean_ctor_get(v___x_218_, 0);
lean_inc(v_fst_219_);
v_snd_220_ = lean_ctor_get(v___x_218_, 1);
lean_inc(v_snd_220_);
lean_dec_ref(v___x_218_);
v___x_221_ = ((lean_object*)(l_main___closed__1));
v___x_222_ = l_List_elem___at___00main_spec__1(v___x_221_, v_fst_219_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec(v_snd_220_);
lean_dec(v_fst_219_);
v___x_223_ = ((lean_object*)(l_main___closed__3));
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
return v___x_224_;
}
else
{
lean_object* v___x_225_; uint8_t v___x_226_; lean_object* v___x_227_; 
v___x_225_ = ((lean_object*)(l_main___closed__4));
v___x_226_ = l_List_elem___at___00main_spec__1(v___x_225_, v_fst_219_);
lean_dec(v_fst_219_);
v___x_227_ = l_checkExport(v_snd_220_, v___x_226_);
lean_dec(v_snd_220_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = _lean_main(v_args_228_);
return v_res_230_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Lean_Replay(uint8_t builtin);
lean_object* initialize_LeanExport_Parse(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanChecker(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Replay(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanExport_Parse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_checkExport___boxed__const__1 = _init_l_checkExport___boxed__const__1();
lean_mark_persistent(l_checkExport___boxed__const__1);
l_checkExport___boxed__const__2 = _init_l_checkExport___boxed__const__2();
lean_mark_persistent(l_checkExport___boxed__const__2);
return lean_io_result_mk_ok(lean_box(0));
}
char ** lean_setup_args(int argc, char ** argv);
#if defined(WIN32) || defined(_WIN32)
#include <windows.h>
#endif
lean_object* run_main(int argc, char ** argv) {
    lean_object* in = lean_box(0);
    int i = argc;
    while (i > 1) {
      lean_object* n;
      i--;
      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);
      in = n;
    }
    return _lean_main(in);
}
int main(int argc, char ** argv) {
#if defined(WIN32) || defined(_WIN32)
  SetErrorMode(SEM_FAILCRITICALERRORS);
  SetConsoleOutputCP(CP_UTF8);
#endif
  lean_object* res;
  argv = lean_setup_args(argc, argv);
  res = initialize_LeanChecker(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = lean_unbox_uint32(lean_io_result_get_value(res));
    lean_dec_ref(res);
    lean_finalize_for_exit_with_code(ret);
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    lean_finalize_for_exit_with_code(1);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
