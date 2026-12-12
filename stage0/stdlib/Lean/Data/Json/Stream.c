// Lean compiler output
// Module: Lean.Data.Json.Stream
// Imports: public import Lean.Data.Json.Parser public import Lean.Data.Json.Printer import Init.While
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
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_ByteArray_isEmpty(lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Stream was closed after "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " bytes"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readUTF8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid UTF-8"};
static const lean_object* l_Lean_IO_FS_Stream_readUTF8___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readUTF8___closed__0_value;
static lean_once_cell_t l_Lean_IO_FS_Stream_readUTF8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_readUTF8___closed__1;
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readUTF8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readUTF8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readJson___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeJson___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(lean_object* v_nBytes_4_, lean_object* v___x_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_8_ = lean_byte_array_size(v_a_6_);
v___x_9_ = lean_nat_dec_lt(v___x_8_, v_nBytes_4_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
lean_dec_ref(v___x_5_);
v___x_10_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_10_, 0, v_a_6_);
return v___x_10_;
}
else
{
lean_object* v___x_11_; size_t v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_11_ = lean_nat_sub(v_nBytes_4_, v___x_8_);
v___x_12_ = lean_usize_of_nat(v___x_11_);
lean_dec(v___x_11_);
v___x_13_ = lean_box_usize(v___x_12_);
lean_inc_ref(v___x_5_);
v___x_14_ = lean_apply_2(v___x_5_, v___x_13_, lean_box(0));
if (lean_obj_tag(v___x_14_) == 0)
{
lean_object* v_a_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_37_; 
v_a_15_ = lean_ctor_get(v___x_14_, 0);
v_isSharedCheck_37_ = !lean_is_exclusive(v___x_14_);
if (v_isSharedCheck_37_ == 0)
{
v___x_17_ = v___x_14_;
v_isShared_18_ = v_isSharedCheck_37_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_a_15_);
lean_dec(v___x_14_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_37_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
uint8_t v___x_19_; 
v___x_19_ = l_ByteArray_isEmpty(v_a_15_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
lean_del_object(v___x_17_);
v___x_20_ = lean_unsigned_to_nat(0u);
v___x_21_ = lean_byte_array_size(v_a_15_);
v___x_22_ = lean_byte_array_copy_slice(v_a_15_, v___x_20_, v_a_6_, v___x_8_, v___x_21_, v___x_19_);
lean_dec(v_a_15_);
v_a_6_ = v___x_22_;
goto _start;
}
else
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_35_; 
lean_dec(v_a_15_);
lean_dec_ref(v_a_6_);
lean_dec_ref(v___x_5_);
v___x_24_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0));
v___x_25_ = l_Nat_reprFast(v___x_8_);
v___x_26_ = lean_string_append(v___x_24_, v___x_25_);
lean_dec_ref(v___x_25_);
v___x_27_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1));
v___x_28_ = lean_string_append(v___x_26_, v___x_27_);
v___x_29_ = l_Nat_reprFast(v_nBytes_4_);
v___x_30_ = lean_string_append(v___x_28_, v___x_29_);
lean_dec_ref(v___x_29_);
v___x_31_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2));
v___x_32_ = lean_string_append(v___x_30_, v___x_31_);
v___x_33_ = lean_mk_io_user_error(v___x_32_);
if (v_isShared_18_ == 0)
{
lean_ctor_set_tag(v___x_17_, 1);
lean_ctor_set(v___x_17_, 0, v___x_33_);
v___x_35_ = v___x_17_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_33_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
}
}
else
{
lean_dec_ref(v_a_6_);
lean_dec_ref(v___x_5_);
return v___x_14_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___boxed(lean_object* v_nBytes_38_, lean_object* v___x_39_, lean_object* v_a_40_, lean_object* v___y_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(v_nBytes_38_, v___x_39_, v_a_40_);
lean_dec(v_nBytes_38_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(lean_object* v_h_43_, lean_object* v_nBytes_44_){
_start:
{
lean_object* v_read_46_; size_t v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v_read_46_ = lean_ctor_get(v_h_43_, 1);
lean_inc_ref_n(v_read_46_, 2);
lean_dec_ref(v_h_43_);
v___x_47_ = lean_usize_of_nat(v_nBytes_44_);
v___x_48_ = lean_box_usize(v___x_47_);
v___x_49_ = lean_apply_2(v_read_46_, v___x_48_, lean_box(0));
if (lean_obj_tag(v___x_49_) == 0)
{
lean_object* v_a_50_; lean_object* v___x_51_; 
v_a_50_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_a_50_);
lean_dec_ref_known(v___x_49_, 1);
v___x_51_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(v_nBytes_44_, v_read_46_, v_a_50_);
return v___x_51_;
}
else
{
lean_dec_ref(v_read_46_);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly___boxed(lean_object* v_h_52_, lean_object* v_nBytes_53_, lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(v_h_52_, v_nBytes_53_);
lean_dec(v_nBytes_53_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0(lean_object* v_nBytes_56_, lean_object* v___x_57_, lean_object* v_inst_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(v_nBytes_56_, v___x_57_, v_a_59_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___boxed(lean_object* v_nBytes_62_, lean_object* v___x_63_, lean_object* v_inst_64_, lean_object* v_a_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
v_res_67_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0(v_nBytes_62_, v___x_63_, v_inst_64_, v_a_65_);
lean_dec(v_nBytes_62_);
return v_res_67_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_readUTF8___closed__1(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = ((lean_object*)(l_Lean_IO_FS_Stream_readUTF8___closed__0));
v___x_70_ = lean_mk_io_user_error(v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readUTF8(lean_object* v_h_71_, lean_object* v_nBytes_72_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(v_h_71_, v_nBytes_72_);
if (lean_obj_tag(v___x_74_) == 0)
{
lean_object* v_a_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_88_; 
v_a_75_ = lean_ctor_get(v___x_74_, 0);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_88_ == 0)
{
v___x_77_ = v___x_74_;
v_isShared_78_ = v_isSharedCheck_88_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_a_75_);
lean_dec(v___x_74_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_88_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
uint8_t v___x_79_; 
v___x_79_ = lean_string_validate_utf8(v_a_75_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; lean_object* v___x_82_; 
lean_dec(v_a_75_);
v___x_80_ = lean_obj_once(&l_Lean_IO_FS_Stream_readUTF8___closed__1, &l_Lean_IO_FS_Stream_readUTF8___closed__1_once, _init_l_Lean_IO_FS_Stream_readUTF8___closed__1);
if (v_isShared_78_ == 0)
{
lean_ctor_set_tag(v___x_77_, 1);
lean_ctor_set(v___x_77_, 0, v___x_80_);
v___x_82_ = v___x_77_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_80_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
else
{
lean_object* v___x_84_; lean_object* v___x_86_; 
v___x_84_ = lean_string_from_utf8_unchecked(v_a_75_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 0, v___x_84_);
v___x_86_ = v___x_77_;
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
}
else
{
lean_object* v_a_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_96_; 
v_a_89_ = lean_ctor_get(v___x_74_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v___x_74_);
if (v_isSharedCheck_96_ == 0)
{
v___x_91_ = v___x_74_;
v_isShared_92_ = v_isSharedCheck_96_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_a_89_);
lean_dec(v___x_74_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_96_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_94_; 
if (v_isShared_92_ == 0)
{
v___x_94_ = v___x_91_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v_a_89_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
return v___x_94_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readUTF8___boxed(lean_object* v_h_97_, lean_object* v_nBytes_98_, lean_object* v_a_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_IO_FS_Stream_readUTF8(v_h_97_, v_nBytes_98_);
lean_dec(v_nBytes_98_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(lean_object* v_e_101_){
_start:
{
if (lean_obj_tag(v_e_101_) == 0)
{
lean_object* v_a_103_; lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_111_; 
v_a_103_ = lean_ctor_get(v_e_101_, 0);
v_isSharedCheck_111_ = !lean_is_exclusive(v_e_101_);
if (v_isSharedCheck_111_ == 0)
{
v___x_105_ = v_e_101_;
v_isShared_106_ = v_isSharedCheck_111_;
goto v_resetjp_104_;
}
else
{
lean_inc(v_a_103_);
lean_dec(v_e_101_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_111_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___x_107_; lean_object* v___x_109_; 
v___x_107_ = lean_mk_io_user_error(v_a_103_);
if (v_isShared_106_ == 0)
{
lean_ctor_set_tag(v___x_105_, 1);
lean_ctor_set(v___x_105_, 0, v___x_107_);
v___x_109_ = v___x_105_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_107_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
}
else
{
lean_object* v_a_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_119_; 
v_a_112_ = lean_ctor_get(v_e_101_, 0);
v_isSharedCheck_119_ = !lean_is_exclusive(v_e_101_);
if (v_isSharedCheck_119_ == 0)
{
v___x_114_ = v_e_101_;
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_a_112_);
lean_dec(v_e_101_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_119_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_117_; 
if (v_isShared_115_ == 0)
{
lean_ctor_set_tag(v___x_114_, 0);
v___x_117_ = v___x_114_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_a_112_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg___boxed(lean_object* v_e_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(v_e_120_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0(lean_object* v_00_u03b1_123_, lean_object* v_e_124_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(v_e_124_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___boxed(lean_object* v_00_u03b1_127_, lean_object* v_e_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0(v_00_u03b1_127_, v_e_128_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readJson(lean_object* v_h_131_, lean_object* v_nBytes_132_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(v_h_131_, v_nBytes_132_);
if (lean_obj_tag(v___x_134_) == 0)
{
lean_object* v_a_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_147_; 
v_a_135_ = lean_ctor_get(v___x_134_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_147_ == 0)
{
v___x_137_ = v___x_134_;
v_isShared_138_ = v_isSharedCheck_147_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_a_135_);
lean_dec(v___x_134_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_147_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
uint8_t v___x_139_; 
v___x_139_ = lean_string_validate_utf8(v_a_135_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; lean_object* v___x_142_; 
lean_dec(v_a_135_);
v___x_140_ = lean_obj_once(&l_Lean_IO_FS_Stream_readUTF8___closed__1, &l_Lean_IO_FS_Stream_readUTF8___closed__1_once, _init_l_Lean_IO_FS_Stream_readUTF8___closed__1);
if (v_isShared_138_ == 0)
{
lean_ctor_set_tag(v___x_137_, 1);
lean_ctor_set(v___x_137_, 0, v___x_140_);
v___x_142_ = v___x_137_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v___x_140_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
else
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
lean_del_object(v___x_137_);
v___x_144_ = lean_string_from_utf8_unchecked(v_a_135_);
v___x_145_ = l_Lean_Json_parse(v___x_144_);
v___x_146_ = l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(v___x_145_);
return v___x_146_;
}
}
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_155_; 
v_a_148_ = lean_ctor_get(v___x_134_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_155_ == 0)
{
v___x_150_ = v___x_134_;
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v___x_134_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_a_148_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readJson___boxed(lean_object* v_h_156_, lean_object* v_nBytes_157_, lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l_Lean_IO_FS_Stream_readJson(v_h_156_, v_nBytes_157_);
lean_dec(v_nBytes_157_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeJson(lean_object* v_h_160_, lean_object* v_j_161_){
_start:
{
lean_object* v_flush_163_; lean_object* v_putStr_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v_flush_163_ = lean_ctor_get(v_h_160_, 0);
lean_inc_ref(v_flush_163_);
v_putStr_164_ = lean_ctor_get(v_h_160_, 4);
lean_inc_ref(v_putStr_164_);
lean_dec_ref(v_h_160_);
v___x_165_ = l_Lean_Json_compress(v_j_161_);
v___x_166_ = lean_apply_2(v_putStr_164_, v___x_165_, lean_box(0));
if (lean_obj_tag(v___x_166_) == 0)
{
lean_object* v___x_167_; 
lean_dec_ref_known(v___x_166_, 1);
v___x_167_ = lean_apply_1(v_flush_163_, lean_box(0));
return v___x_167_;
}
else
{
lean_dec_ref(v_flush_163_);
return v___x_166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeJson___boxed(lean_object* v_h_168_, lean_object* v_j_169_, lean_object* v_a_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l_Lean_IO_FS_Stream_writeJson(v_h_168_, v_j_169_);
return v_res_171_;
}
}
lean_object* runtime_initialize_Lean_Data_Json_Parser(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json_Printer(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Json_Stream(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_Printer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Json_Stream(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Json_Parser(uint8_t builtin);
lean_object* initialize_Lean_Data_Json_Printer(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Json_Stream(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Json_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json_Printer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json_Stream(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Json_Stream(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Json_Stream(builtin);
}
#ifdef __cplusplus
}
#endif
