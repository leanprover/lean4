// Lean compiler output
// Module: LeanExport
// Imports: public import Init public meta import Init public import LeanExport.Basic public import LeanExport.Parse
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
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_decodeNameLit(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_findSysroot(lean_object*);
struct lean_results_1 l_Lean_initSearchPath(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_Options_empty;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
lean_object* l_List_tail_x3f___redArg(lean_object*);
struct lean_results_1 l_LeanExport_dumpEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00main_spec__0(lean_object*);
static const lean_string_object l_List_partition_loop___at___00main_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "--"};
static const lean_object* l_List_partition_loop___at___00main_spec__1___closed__0 = (const lean_object*)&l_List_partition_loop___at___00main_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_List_partition_loop___at___00main_spec__1(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00main_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_List_mapTR_loop___at___00main_spec__4___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00main_spec__4___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00main_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_List_mapTR_loop___at___00main_spec__4___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00main_spec__4___closed__1_value;
static const lean_string_object l_List_mapTR_loop___at___00main_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_List_mapTR_loop___at___00main_spec__4___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00main_spec__4___closed__2_value;
static const lean_string_object l_List_mapTR_loop___at___00main_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_List_mapTR_loop___at___00main_spec__4___closed__3 = (const lean_object*)&l_List_mapTR_loop___at___00main_spec__4___closed__3_value;
static lean_once_cell_t l_List_mapTR_loop___at___00main_spec__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00main_spec__4___closed__4;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00main_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_span_loop___at___00main_spec__2(lean_object*, lean_object*);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_ctor_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
static const lean_array_object l_main___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__2 = (const lean_object*)&l_main___closed__2_value;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00main_spec__0(lean_object* v_msg_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(0);
v___x_3_ = lean_panic_fn_borrowed(v___x_2_, v_msg_1_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00main_spec__1(lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
if (!lean_is_scalar(v_a_5_))
{
lean_object* v_head_18_; lean_object* v_tail_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_49_; 
v_head_18_ = lean_ctor_get(v_a_5_, 0);
v_tail_19_ = lean_ctor_get(v_a_5_, 1);
v_isSharedCheck_49_ = !lean_is_exclusive(v_a_5_);
if (v_isSharedCheck_49_ == 0)
{
v___x_21_ = v_a_5_;
v_isShared_22_ = v_isSharedCheck_49_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_tail_19_);
lean_inc(v_head_18_);
lean_dec(v_a_5_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_49_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v_fst_23_; lean_object* v_snd_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_48_; 
v_fst_23_ = lean_ctor_get(v_a_6_, 0);
v_snd_24_ = lean_ctor_get(v_a_6_, 1);
v_isSharedCheck_48_ = !lean_is_exclusive(v_a_6_);
if (v_isSharedCheck_48_ == 0)
{
v___x_26_ = v_a_6_;
v_isShared_27_ = v_isSharedCheck_48_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_snd_24_);
lean_inc(v_fst_23_);
lean_dec(v_a_6_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_48_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_36_ = lean_string_utf8_byte_size(v_head_18_);
v___x_37_ = lean_unsigned_to_nat(2u);
v___x_38_ = lean_nat_dec_le(v___x_37_, v___x_36_);
if (v___x_38_ == 0)
{
goto v___jp_28_;
}
else
{
lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v___x_41_; 
v___x_39_ = ((lean_object*)(l_List_partition_loop___at___00main_spec__1___closed__0));
v___x_40_ = lean_unsigned_to_nat(0u);
v___x_41_ = lean_string_memcmp(v_head_18_, v___x_39_, v___x_40_, v___x_40_, v___x_37_);
if (v___x_41_ == 0)
{
goto v___jp_28_;
}
else
{
lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_42_ = lean_unsigned_to_nat(3u);
v___x_43_ = lean_string_length(v_head_18_);
v___x_44_ = lean_nat_dec_le(v___x_42_, v___x_43_);
if (v___x_44_ == 0)
{
goto v___jp_28_;
}
else
{
lean_object* v___x_45_; lean_object* v___x_46_; 
lean_del_object(v___x_26_);
lean_del_object(v___x_21_);
v___x_45_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_45_, 0, v_head_18_);
lean_ctor_set(v___x_45_, 1, v_fst_23_);
v___x_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
lean_ctor_set(v___x_46_, 1, v_snd_24_);
v_a_5_ = v_tail_19_;
v_a_6_ = v___x_46_;
goto _start;
}
}
}
v___jp_28_:
{
lean_object* v___x_30_; 
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 1, v_snd_24_);
v___x_30_ = v___x_21_;
goto v_reusejp_29_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v_head_18_);
lean_ctor_set(v_reuseFailAlloc_35_, 1, v_snd_24_);
v___x_30_ = v_reuseFailAlloc_35_;
goto v_reusejp_29_;
}
v_reusejp_29_:
{
lean_object* v___x_32_; 
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 1, v___x_30_);
v___x_32_ = v___x_26_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v_fst_23_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v___x_30_);
v___x_32_ = v_reuseFailAlloc_34_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
v_a_5_ = v_tail_19_;
v_a_6_ = v___x_32_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_fst_7_; lean_object* v_snd_8_; lean_object* v___x_10_; uint8_t v_isShared_11_; uint8_t v_isSharedCheck_17_; 
v_fst_7_ = lean_ctor_get(v_a_6_, 0);
v_snd_8_ = lean_ctor_get(v_a_6_, 1);
v_isSharedCheck_17_ = !lean_is_exclusive(v_a_6_);
if (v_isSharedCheck_17_ == 0)
{
v___x_10_ = v_a_6_;
v_isShared_11_ = v_isSharedCheck_17_;
goto v_resetjp_9_;
}
else
{
lean_inc(v_snd_8_);
lean_inc(v_fst_7_);
lean_dec(v_a_6_);
v___x_10_ = lean_box(0);
v_isShared_11_ = v_isSharedCheck_17_;
goto v_resetjp_9_;
}
v_resetjp_9_:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_15_; 
v___x_12_ = l_List_reverse___redArg(v_fst_7_);
v___x_13_ = l_List_reverse___redArg(v_snd_8_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 1, v___x_13_);
lean_ctor_set(v___x_10_, 0, v___x_12_);
v___x_15_ = v___x_10_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v___x_12_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v___x_13_);
v___x_15_ = v_reuseFailAlloc_16_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
return v___x_15_;
}
}
}
}
}
static lean_object* _init_l_List_mapTR_loop___at___00main_spec__4___closed__4(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_54_ = ((lean_object*)(l_List_mapTR_loop___at___00main_spec__4___closed__3));
v___x_55_ = lean_unsigned_to_nat(14u);
v___x_56_ = lean_unsigned_to_nat(22u);
v___x_57_ = ((lean_object*)(l_List_mapTR_loop___at___00main_spec__4___closed__2));
v___x_58_ = ((lean_object*)(l_List_mapTR_loop___at___00main_spec__4___closed__1));
v___x_59_ = l_mkPanicMessageWithDecl(v___x_58_, v___x_57_, v___x_56_, v___x_55_, v___x_54_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00main_spec__4(lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
if (!lean_is_scalar(v_a_60_))
{
lean_object* v_head_63_; lean_object* v_tail_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_80_; 
v_head_63_ = lean_ctor_get(v_a_60_, 0);
v_tail_64_ = lean_ctor_get(v_a_60_, 1);
v_isSharedCheck_80_ = !lean_is_exclusive(v_a_60_);
if (v_isSharedCheck_80_ == 0)
{
v___x_66_ = v_a_60_;
v_isShared_67_ = v_isSharedCheck_80_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_tail_64_);
lean_inc(v_head_63_);
lean_dec(v_a_60_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_80_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___y_69_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = ((lean_object*)(l_List_mapTR_loop___at___00main_spec__4___closed__0));
v___x_75_ = lean_string_append(v___x_74_, v_head_63_);
lean_dec(v_head_63_);
v___x_76_ = l_Lean_Syntax_decodeNameLit(v___x_75_);
if (!lean_is_scalar(v___x_76_))
{
lean_object* v_val_79_; 
v_val_79_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_val_79_);
lean_dec_ref_known(v___x_76_, 1);
v___y_69_ = v_val_79_;
goto v___jp_68_;
}
else
{
lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_77_ = lean_obj_once(&l_List_mapTR_loop___at___00main_spec__4___closed__4, &l_List_mapTR_loop___at___00main_spec__4___closed__4_once, _init_l_List_mapTR_loop___at___00main_spec__4___closed__4);
v___x_78_ = l_panic___at___00main_spec__0(v___x_77_);
v___y_69_ = v___x_78_;
goto v___jp_68_;
}
v___jp_68_:
{
lean_object* v___x_71_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 1, v_a_61_);
lean_ctor_set(v___x_66_, 0, v___y_69_);
v___x_71_ = v___x_66_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v___y_69_);
lean_ctor_set(v_reuseFailAlloc_73_, 1, v_a_61_);
v___x_71_ = v_reuseFailAlloc_73_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
v_a_60_ = v_tail_64_;
v_a_61_ = v___x_71_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_62_; 
v___x_62_ = l_List_reverse___redArg(v_a_61_);
return v___x_62_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__3(size_t v_sz_81_, size_t v_i_82_, lean_object* v_bs_83_){
_start:
{
uint8_t v___x_84_; 
v___x_84_ = lean_usize_dec_lt(v_i_82_, v_sz_81_);
if (v___x_84_ == 0)
{
return v_bs_83_;
}
else
{
lean_object* v_v_85_; lean_object* v___x_86_; lean_object* v_bs_x27_87_; lean_object* v___y_89_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_v_85_ = lean_array_uget(v_bs_83_, v_i_82_);
v___x_86_ = lean_unsigned_to_nat(0u);
v_bs_x27_87_ = lean_array_uset(v_bs_83_, v_i_82_, v___x_86_);
v___x_96_ = ((lean_object*)(l_List_mapTR_loop___at___00main_spec__4___closed__0));
v___x_97_ = lean_string_append(v___x_96_, v_v_85_);
lean_dec(v_v_85_);
v___x_98_ = l_Lean_Syntax_decodeNameLit(v___x_97_);
if (!lean_is_scalar(v___x_98_))
{
lean_object* v_val_101_; 
v_val_101_ = lean_ctor_get(v___x_98_, 0);
lean_inc(v_val_101_);
lean_dec_ref_known(v___x_98_, 1);
v___y_89_ = v_val_101_;
goto v___jp_88_;
}
else
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = lean_obj_once(&l_List_mapTR_loop___at___00main_spec__4___closed__4, &l_List_mapTR_loop___at___00main_spec__4___closed__4_once, _init_l_List_mapTR_loop___at___00main_spec__4___closed__4);
v___x_100_ = l_panic___at___00main_spec__0(v___x_99_);
v___y_89_ = v___x_100_;
goto v___jp_88_;
}
v___jp_88_:
{
uint8_t v___x_90_; lean_object* v___x_91_; size_t v___x_92_; size_t v___x_93_; lean_object* v___x_94_; 
v___x_90_ = 0;
v___x_91_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_91_, 0, v___y_89_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*1, v___x_90_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*1 + 1, v___x_84_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*1 + 2, v___x_90_);
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_add(v_i_82_, v___x_92_);
v___x_94_ = lean_array_uset(v_bs_x27_87_, v_i_82_, v___x_91_);
v_i_82_ = v___x_93_;
v_bs_83_ = v___x_94_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__3___boxed(lean_object* v_sz_102_, lean_object* v_i_103_, lean_object* v_bs_104_){
_start:
{
size_t v_sz_boxed_105_; size_t v_i_boxed_106_; lean_object* v_res_107_; 
v_sz_boxed_105_ = lean_unbox_usize(v_sz_102_);
lean_dec(v_sz_102_);
v_i_boxed_106_ = lean_unbox_usize(v_i_103_);
lean_dec(v_i_103_);
v_res_107_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__3(v_sz_boxed_105_, v_i_boxed_106_, v_bs_104_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_List_span_loop___at___00main_spec__2(lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
if (!lean_is_scalar(v_a_108_))
{
lean_object* v_head_112_; lean_object* v_tail_113_; lean_object* v___x_114_; uint8_t v___x_115_; 
v_head_112_ = lean_ctor_get(v_a_108_, 0);
v_tail_113_ = lean_ctor_get(v_a_108_, 1);
v___x_114_ = ((lean_object*)(l_List_partition_loop___at___00main_spec__1___closed__0));
v___x_115_ = lean_string_dec_eq(v_head_112_, v___x_114_);
if (v___x_115_ == 0)
{
lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_123_; 
lean_inc(v_tail_113_);
lean_inc(v_head_112_);
v_isSharedCheck_123_ = !lean_is_exclusive(v_a_108_);
if (v_isSharedCheck_123_ == 0)
{
lean_object* v_unused_124_; lean_object* v_unused_125_; 
v_unused_124_ = lean_ctor_get(v_a_108_, 1);
lean_dec(v_unused_124_);
v_unused_125_ = lean_ctor_get(v_a_108_, 0);
lean_dec(v_unused_125_);
v___x_117_ = v_a_108_;
v_isShared_118_ = v_isSharedCheck_123_;
goto v_resetjp_116_;
}
else
{
lean_dec(v_a_108_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_123_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v___x_120_; 
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v_a_109_);
v___x_120_ = v___x_117_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v_head_112_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_a_109_);
v___x_120_ = v_reuseFailAlloc_122_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
v_a_108_ = v_tail_113_;
v_a_109_ = v___x_120_;
goto _start;
}
}
}
else
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = l_List_reverse___redArg(v_a_109_);
v___x_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v_a_108_);
return v___x_127_;
}
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = l_List_reverse___redArg(v_a_109_);
v___x_111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v_a_108_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_133_){
_start:
{
lean_object* v___x_135_; lean_object* v___y_136_; uint8_t v___y_137_; 
v___x_135_ = ((lean_object*)(l_main___closed__0));
{
struct lean_results_1 _res = l_Lean_findSysroot(v___x_135_);
v___y_136_ = _res.v0;
v___y_137_ = _res.v1;
}
if (v___y_137_ == 0)
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_initSearchPath(v___y_136_, v___x_138_);
v___x_139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_139_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_139_) == 0)
{
lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_178_; 
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_139_);
if (v_isSharedCheck_178_ == 0)
{
lean_object* v_unused_179_; 
v_unused_179_ = lean_ctor_get(v___x_139_, 0);
lean_dec(v_unused_179_);
v___x_141_ = v___x_139_;
v_isShared_142_ = v_isSharedCheck_178_;
goto v_resetjp_140_;
}
else
{
lean_dec(v___x_139_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_178_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v_fst_145_; lean_object* v_snd_146_; lean_object* v___x_147_; lean_object* v_fst_148_; lean_object* v_snd_149_; lean_object* v___x_150_; size_t v_sz_151_; size_t v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; uint32_t v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; uint8_t v___x_158_; lean_object* v___x_159_; lean_object* v___y_160_; uint8_t v___y_161_; 
v___x_143_ = ((lean_object*)(l_main___closed__1));
v___x_144_ = l_List_partition_loop___at___00main_spec__1(v_args_133_, v___x_143_);
v_fst_145_ = lean_ctor_get(v___x_144_, 0);
lean_inc(v_fst_145_);
v_snd_146_ = lean_ctor_get(v___x_144_, 1);
lean_inc(v_snd_146_);
lean_dec_ref(v___x_144_);
v___x_147_ = l_List_span_loop___at___00main_spec__2(v_snd_146_, v___x_138_);
v_fst_148_ = lean_ctor_get(v___x_147_, 0);
lean_inc(v_fst_148_);
v_snd_149_ = lean_ctor_get(v___x_147_, 1);
lean_inc(v_snd_149_);
lean_dec_ref(v___x_147_);
v___x_150_ = lean_array_mk(v_fst_148_);
v_sz_151_ = lean_array_size(v___x_150_);
v___x_152_ = ((size_t)0ULL);
v___x_153_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__3(v_sz_151_, v___x_152_, v___x_150_);
v___x_154_ = l_Lean_Options_empty;
v___x_155_ = 0;
v___x_156_ = ((lean_object*)(l_main___closed__2));
v___x_157_ = 0;
v___x_158_ = 2;
v___x_159_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_importModules(v___x_153_, v___x_154_, v___x_155_, v___x_156_, v___x_157_, v___x_157_, v___x_158_, v___x_159_, v___x_157_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
lean_object* v___x_162_; 
lean_del_object(v___x_141_);
v___x_162_ = l_List_tail_x3f___redArg(v_snd_149_);
lean_dec(v_snd_149_);
if (!lean_is_scalar(v___x_162_))
{
lean_object* v_val_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_174_; 
v_val_165_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_174_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_174_ == 0)
{
v___x_167_ = v___x_162_;
v_isShared_168_ = v_isSharedCheck_174_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_val_165_);
lean_dec(v___x_162_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_174_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_169_ = l_List_mapTR_loop___at___00main_spec__4(v_val_165_, v___x_138_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 0, v___x_169_);
v___x_171_ = v___x_167_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_169_);
v___x_171_ = v_reuseFailAlloc_173_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
lean_object* v___x_172_; 
{
struct lean_results_1 _res = l_LeanExport_dumpEnv(v___y_160_, v___x_171_, v_fst_145_);
v___x_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_172_, 0, _res.v0);
}
return v___x_172_;
}
}
}
else
{
lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_163_ = lean_box(0);
{
struct lean_results_1 _res = l_LeanExport_dumpEnv(v___y_160_, v___x_163_, v_fst_145_);
v___x_164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_164_, 0, _res.v0);
}
return v___x_164_;
}
}
else
{
lean_object* v___x_176_; 
lean_dec(v_snd_149_);
lean_dec(v_fst_145_);
if (v_isShared_142_ == 0)
{
lean_ctor_set_tag(v___x_141_, 1);
lean_ctor_set(v___x_141_, 0, v___y_160_);
v___x_176_ = v___x_141_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v___y_160_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
}
}
else
{
lean_dec(v_args_133_);
return v___x_139_;
}
}
else
{
lean_object* v___x_180_; 
lean_dec(v_args_133_);
v___x_180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_180_, 0, v___y_136_);
return v___x_180_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = _lean_main(v_args_181_);
return v_res_183_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_LeanExport_Basic(uint8_t builtin);
lean_object* initialize_LeanExport_Parse(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanExport(uint8_t builtin) {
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
res = initialize_LeanExport_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanExport_Parse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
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
  res = initialize_LeanExport(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = 0;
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
