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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_LeanExport_parseStream(lean_object*);
struct lean_results_1 l_Lean_mkEmptyEnvironment(uint32_t);
lean_object* lean_elab_environment_to_kernel_env(lean_object*);
struct lean_results_1 l_Lean_Kernel_Environment_replay(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00println_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00println_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00println_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_println(lean_object*, uint8_t);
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
LEAN_EXPORT struct lean_results_1 l_checkExport(lean_object*, uint8_t);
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
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(lean_object* v_s_1_){
_start:
{
lean_object* v___x_3_; lean_object* v_putStr_4_; lean_object* v___x_5_; 
v___x_3_ = lean_get_stdout();
v_putStr_4_ = lean_ctor_get(v___x_3_, 4);
lean_inc_ref(v_putStr_4_);
lean_dec_ref(v___x_3_);
v___x_5_ = lean_apply_2(v_putStr_4_, v_s_1_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5_);
lean_dec_ref(v___x_5_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00println_spec__0_spec__0___boxed(lean_object* v_s_6_, lean_object* v_a_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(v_s_6_);
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00println_spec__0(lean_object* v_s_9_){
_start:
{
uint32_t v___x_11_; lean_object* v___x_12_; 
v___x_11_ = 10;
v___x_12_ = lean_string_push(v_s_9_, v___x_11_);
return l_IO_print___at___00IO_println___at___00println_spec__0_spec__0(v___x_12_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00println_spec__0___boxed(lean_object* v_s_15_, lean_object* v_a_16_){
_start:
{
lean_object* v_res_17_; 
{
struct lean_results_1 _res = l_IO_println___at___00println_spec__0(v_s_15_);
v_res_17_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_17_, 0, _res.v0);
}
return v_res_17_;
}
}
LEAN_EXPORT struct lean_results_1 l_println(lean_object* v_msg_18_, uint8_t v_silent_19_){
_start:
{
if (v_silent_19_ == 0)
{
return l_IO_println___at___00println_spec__0(v_msg_18_);
}
else
{
lean_object* v___x_23_; uint8_t v_tag_24_; 
lean_dec_ref(v_msg_18_);
v___x_23_ = lean_box(0);
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_println___boxed(lean_object* v_msg_25_, lean_object* v_silent_26_, lean_object* v_a_27_){
_start:
{
uint8_t v_silent_boxed_28_; lean_object* v_res_29_; 
v_silent_boxed_28_ = lean_unbox(v_silent_26_);
{
struct lean_results_1 _res = l_println(v_msg_25_, v_silent_boxed_28_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(lean_object* v_x_31_, lean_object* v_x_32_){
_start:
{
if (!lean_is_scalar(v_x_32_))
{
lean_object* v_head_33_; lean_object* v_tail_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_head_33_ = lean_ctor_get(v_x_32_, 0);
v_tail_34_ = lean_ctor_get(v_x_32_, 1);
v___x_35_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___closed__0));
v___x_36_ = lean_string_append(v_x_31_, v___x_35_);
v___x_37_ = lean_string_append(v___x_36_, v_head_33_);
v_x_31_ = v___x_37_;
v_x_32_ = v_tail_34_;
goto _start;
}
else
{
return v_x_31_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0___boxed(lean_object* v_x_39_, lean_object* v_x_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(v_x_39_, v_x_40_);
lean_dec(v_x_40_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00checkExport_spec__0(lean_object* v_x_45_){
_start:
{
if (!lean_is_scalar(v_x_45_))
{
lean_object* v_tail_47_; 
v_tail_47_ = lean_ctor_get(v_x_45_, 1);
if (!lean_is_scalar(v_tail_47_))
{
lean_object* v_head_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; uint32_t v___x_57_; lean_object* v___x_58_; 
v_head_53_ = lean_ctor_get(v_x_45_, 0);
v___x_54_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__1));
v___x_55_ = lean_string_append(v___x_54_, v_head_53_);
v___x_56_ = l_List_foldl___at___00List_toString___at___00checkExport_spec__0_spec__0(v___x_55_, v_tail_47_);
v___x_57_ = 93;
v___x_58_ = lean_string_push(v___x_56_, v___x_57_);
return v___x_58_;
}
else
{
lean_object* v_head_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v_head_48_ = lean_ctor_get(v_x_45_, 0);
v___x_49_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__1));
v___x_50_ = lean_string_append(v___x_49_, v_head_48_);
v___x_51_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__2));
v___x_52_ = lean_string_append(v___x_50_, v___x_51_);
return v___x_52_;
}
}
else
{
lean_object* v___x_46_; 
v___x_46_ = ((lean_object*)(l_List_toString___at___00checkExport_spec__0___closed__0));
return v___x_46_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00checkExport_spec__0___boxed(lean_object* v_x_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_List_toString___at___00checkExport_spec__0(v_x_59_);
lean_dec(v_x_59_);
return v_res_60_;
}
}
static lean_object* _init_l_checkExport___boxed__const__1(void){
_start:
{
uint32_t v___x_64_; lean_object* v___x_65_; 
v___x_64_ = 1;
v___x_65_ = lean_box_uint32(v___x_64_);
return v___x_65_;
}
}
static lean_object* _init_l_checkExport___boxed__const__2(void){
_start:
{
uint32_t v___x_66_; lean_object* v___x_67_; 
v___x_66_ = 0;
v___x_67_ = lean_box_uint32(v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT struct lean_results_1 l_checkExport(lean_object* v_args_68_, uint8_t v_silent_69_){
_start:
{
lean_object* v_a_78_; 
if (lean_obj_tag(v_args_68_) == 1)
{
lean_object* v_tail_87_; 
v_tail_87_ = lean_ctor_get(v_args_68_, 1);
if (lean_obj_tag(v_tail_87_) == 0)
{
lean_object* v_head_88_; uint8_t v___x_89_; lean_object* v___x_90_; 
v_head_88_ = lean_ctor_get(v_args_68_, 0);
v___x_89_ = 0;
v___x_90_ = lean_io_prim_handle_mk(v_head_88_, v___x_89_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v___x_92_; lean_object* v___y_93_; uint8_t v___y_94_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_91_);
lean_dec_ref_known(v___x_90_, 1);
v___x_92_ = lean_stream_of_handle(v_a_91_);
{
struct lean_results_1 _res = l_LeanExport_parseStream(v___x_92_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
uint32_t v___x_95_; lean_object* v___y_96_; uint8_t v___y_97_; 
v___x_95_ = 0;
{
struct lean_results_1 _res = l_Lean_mkEmptyEnvironment(v___x_95_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
lean_object* v_constMap_98_; lean_object* v___x_99_; lean_object* v___y_100_; uint8_t v___y_101_; 
v_constMap_98_ = lean_ctor_get(v___y_93_, 0);
lean_inc_ref(v_constMap_98_);
lean_dec(v___y_93_);
v___x_99_ = lean_elab_environment_to_kernel_env(v___y_96_);
lean_dec(v___y_96_);
{
struct lean_results_1 _res = l_Lean_Kernel_Environment_replay(v_constMap_98_, v___x_99_);
v___y_100_ = _res.v0;
v___y_101_ = _res.v1;
}
if (v___y_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___y_103_; uint8_t v___y_104_; 
lean_dec(v___y_100_);
v___x_102_ = ((lean_object*)(l_checkExport___closed__2));
{
struct lean_results_1 _res = l_println(v___x_102_, v_silent_69_);
v___y_103_ = _res.v0;
v___y_104_ = _res.v1;
}
if (v___y_104_ == 0)
{
uint8_t v_tag_105_; lean_object* v___x_106_; 
lean_dec(v___y_103_);
v_tag_105_ = 0;
v___x_106_ = l_checkExport___boxed__const__2;
struct lean_results_1 _res = {v___x_106_, v_tag_105_};
return _res;
}
else
{
v_a_78_ = v___y_103_;
goto v___jp_77_;
}
}
else
{
v_a_78_ = v___y_100_;
goto v___jp_77_;
}
}
else
{
uint8_t v_tag_107_; 
lean_dec(v___y_93_);
v_tag_107_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_107_};
return _res;
}
}
else
{
uint8_t v_tag_108_; 
v_tag_108_ = 1;
struct lean_results_1 _res = {v___y_93_, v_tag_108_};
return _res;
}
}
else
{
lean_object* v_a_109_; uint8_t v_tag_110_; 
v_a_109_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_109_);
lean_dec_ref_known(v___x_90_, 1);
v_tag_110_ = 1;
struct lean_results_1 _res = {v_a_109_, v_tag_110_};
return _res;
}
}
else
{
goto v___jp_71_;
}
}
else
{
goto v___jp_71_;
}
v___jp_71_:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; uint8_t v_tag_76_; 
v___x_72_ = ((lean_object*)(l_checkExport___closed__0));
v___x_73_ = l_List_toString___at___00checkExport_spec__0(v_args_68_);
v___x_74_ = lean_string_append(v___x_72_, v___x_73_);
lean_dec_ref(v___x_73_);
v___x_75_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
v_tag_76_ = 1;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
v___jp_77_:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___y_82_; uint8_t v___y_83_; 
v___x_79_ = ((lean_object*)(l_checkExport___closed__1));
v___x_80_ = lean_io_error_to_string(v_a_78_);
v___x_81_ = lean_string_append(v___x_79_, v___x_80_);
lean_dec_ref(v___x_80_);
{
struct lean_results_1 _res = l_println(v___x_81_, v_silent_69_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
uint8_t v_tag_84_; lean_object* v___x_85_; 
lean_dec(v___y_82_);
v_tag_84_ = 0;
v___x_85_ = l_checkExport___boxed__const__1;
struct lean_results_1 _res = {v___x_85_, v_tag_84_};
return _res;
}
else
{
uint8_t v_tag_86_; 
v_tag_86_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_86_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_checkExport___boxed(lean_object* v_args_111_, lean_object* v_silent_112_, lean_object* v_a_113_){
_start:
{
uint8_t v_silent_boxed_114_; lean_object* v_res_115_; 
v_silent_boxed_114_ = lean_unbox(v_silent_112_);
{
struct lean_results_1 _res = l_checkExport(v_args_111_, v_silent_boxed_114_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
lean_dec(v_args_111_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00main_spec__0(lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
if (!lean_is_scalar(v_a_117_))
{
lean_object* v_head_130_; lean_object* v_tail_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_158_; 
v_head_130_ = lean_ctor_get(v_a_117_, 0);
v_tail_131_ = lean_ctor_get(v_a_117_, 1);
v_isSharedCheck_158_ = !lean_is_exclusive(v_a_117_);
if (v_isSharedCheck_158_ == 0)
{
v___x_133_ = v_a_117_;
v_isShared_134_ = v_isSharedCheck_158_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_tail_131_);
lean_inc(v_head_130_);
lean_dec(v_a_117_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_158_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v_fst_135_; lean_object* v_snd_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_157_; 
v_fst_135_ = lean_ctor_get(v_a_118_, 0);
v_snd_136_ = lean_ctor_get(v_a_118_, 1);
v_isSharedCheck_157_ = !lean_is_exclusive(v_a_118_);
if (v_isSharedCheck_157_ == 0)
{
v___x_138_ = v_a_118_;
v_isShared_139_ = v_isSharedCheck_157_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_snd_136_);
lean_inc(v_fst_135_);
lean_dec(v_a_118_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_157_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_148_ = lean_string_utf8_byte_size(v_head_130_);
v___x_149_ = lean_unsigned_to_nat(1u);
v___x_150_ = lean_nat_dec_le(v___x_149_, v___x_148_);
if (v___x_150_ == 0)
{
goto v___jp_140_;
}
else
{
lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_151_ = ((lean_object*)(l_List_partition_loop___at___00main_spec__0___closed__0));
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = lean_string_memcmp(v_head_130_, v___x_151_, v___x_152_, v___x_152_, v___x_149_);
if (v___x_153_ == 0)
{
goto v___jp_140_;
}
else
{
lean_object* v___x_154_; lean_object* v___x_155_; 
lean_del_object(v___x_138_);
lean_del_object(v___x_133_);
v___x_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_154_, 0, v_head_130_);
lean_ctor_set(v___x_154_, 1, v_fst_135_);
v___x_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_ctor_set(v___x_155_, 1, v_snd_136_);
v_a_117_ = v_tail_131_;
v_a_118_ = v___x_155_;
goto _start;
}
}
v___jp_140_:
{
lean_object* v___x_142_; 
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 1, v_snd_136_);
v___x_142_ = v___x_133_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_head_130_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_snd_136_);
v___x_142_ = v_reuseFailAlloc_147_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_144_; 
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v___x_142_);
v___x_144_ = v___x_138_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_fst_135_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v___x_142_);
v___x_144_ = v_reuseFailAlloc_146_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
v_a_117_ = v_tail_131_;
v_a_118_ = v___x_144_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_fst_119_; lean_object* v_snd_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_129_; 
v_fst_119_ = lean_ctor_get(v_a_118_, 0);
v_snd_120_ = lean_ctor_get(v_a_118_, 1);
v_isSharedCheck_129_ = !lean_is_exclusive(v_a_118_);
if (v_isSharedCheck_129_ == 0)
{
v___x_122_ = v_a_118_;
v_isShared_123_ = v_isSharedCheck_129_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_snd_120_);
lean_inc(v_fst_119_);
lean_dec(v_a_118_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_129_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_127_; 
v___x_124_ = l_List_reverse___redArg(v_fst_119_);
v___x_125_ = l_List_reverse___redArg(v_snd_120_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_125_);
lean_ctor_set(v___x_122_, 0, v___x_124_);
v___x_127_ = v___x_122_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v___x_125_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00main_spec__1(lean_object* v_a_159_, lean_object* v_x_160_){
_start:
{
if (!lean_is_scalar(v_x_160_))
{
lean_object* v_head_162_; lean_object* v_tail_163_; uint8_t v___x_164_; 
v_head_162_ = lean_ctor_get(v_x_160_, 0);
v_tail_163_ = lean_ctor_get(v_x_160_, 1);
v___x_164_ = lean_string_dec_eq(v_a_159_, v_head_162_);
if (v___x_164_ == 0)
{
v_x_160_ = v_tail_163_;
goto _start;
}
else
{
return v___x_164_;
}
}
else
{
uint8_t v___x_161_; 
v___x_161_ = 0;
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00main_spec__1___boxed(lean_object* v_a_166_, lean_object* v_x_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l_List_elem___at___00main_spec__1(v_a_166_, v_x_167_);
lean_dec(v_x_167_);
lean_dec_ref(v_a_166_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_177_){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v_fst_181_; lean_object* v_snd_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_179_ = ((lean_object*)(l_main___closed__0));
v___x_180_ = l_List_partition_loop___at___00main_spec__0(v_args_177_, v___x_179_);
v_fst_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_fst_181_);
v_snd_182_ = lean_ctor_get(v___x_180_, 1);
lean_inc(v_snd_182_);
lean_dec_ref(v___x_180_);
v___x_183_ = ((lean_object*)(l_main___closed__1));
v___x_184_ = l_List_elem___at___00main_spec__1(v___x_183_, v_fst_181_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; lean_object* v___x_186_; 
lean_dec(v_snd_182_);
lean_dec(v_fst_181_);
v___x_185_ = ((lean_object*)(l_main___closed__3));
v___x_186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
return v___x_186_;
}
else
{
lean_object* v___x_187_; uint8_t v___x_188_; lean_object* v___x_189_; 
v___x_187_ = ((lean_object*)(l_main___closed__4));
v___x_188_ = l_List_elem___at___00main_spec__1(v___x_187_, v_fst_181_);
lean_dec(v_fst_181_);
{
struct lean_results_1 _res = l_checkExport(v_snd_182_, v___x_188_);
v___x_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_189_, 0, _res.v0);
}
lean_dec(v_snd_182_);
return v___x_189_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = _lean_main(v_args_190_);
return v_res_192_;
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
