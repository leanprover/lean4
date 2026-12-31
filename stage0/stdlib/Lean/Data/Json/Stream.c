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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Stream was closed after "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " bytes"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IO_FS_Stream_readUTF8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "invalid UTF-8"};
static const lean_object* l_Lean_IO_FS_Stream_readUTF8___closed__0 = (const lean_object*)&l_Lean_IO_FS_Stream_readUTF8___closed__0_value;
static lean_once_cell_t l_Lean_IO_FS_Stream_readUTF8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IO_FS_Stream_readUTF8___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readUTF8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readUTF8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readJson___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeJson(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeJson___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(lean_object* v_nBytes_4_, lean_object* v___x_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_8_ = lean_byte_array_size(v_a_6_);
v___x_9_ = lean_nat_dec_lt(v___x_8_, v_nBytes_4_);
if (v___x_9_ == 0)
{
uint8_t v_tag_10_; 
lean_dec_ref(v___x_5_);
v_tag_10_ = 0;
struct lean_results_1 _res = {v_a_6_, v_tag_10_};
return _res;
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
if (lean_ptr_tag(v___x_14_) == 0)
{
lean_object* v_a_15_; uint8_t v___x_16_; 
v_a_15_ = lean_ctor_get(v___x_14_, 0);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_14_, 1);
v___x_16_ = l_ByteArray_isEmpty(v_a_15_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = lean_byte_array_size(v_a_15_);
v___x_19_ = lean_byte_array_copy_slice(v_a_15_, v___x_17_, v_a_6_, v___x_8_, v___x_18_, v___x_16_);
lean_dec(v_a_15_);
v_a_6_ = v___x_19_;
goto _start;
}
else
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v_tag_32_; 
lean_dec(v_a_15_);
lean_dec_ref(v_a_6_);
lean_dec_ref(v___x_5_);
v___x_22_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__0));
v___x_23_ = l_Nat_reprFast(v___x_8_);
v___x_24_ = lean_string_append(v___x_22_, v___x_23_);
lean_dec_ref(v___x_23_);
v___x_25_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__1));
v___x_26_ = lean_string_append(v___x_24_, v___x_25_);
v___x_27_ = l_Nat_reprFast(v_nBytes_4_);
v___x_28_ = lean_string_append(v___x_26_, v___x_27_);
lean_dec_ref(v___x_27_);
v___x_29_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___closed__2));
v___x_30_ = lean_string_append(v___x_28_, v___x_29_);
v___x_31_ = lean_mk_io_user_error(v___x_30_);
v_tag_32_ = 1;
struct lean_results_1 _res = {v___x_31_, v_tag_32_};
return _res;
}
}
else
{
lean_dec_ref(v_a_6_);
lean_dec_ref(v___x_5_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg___boxed(lean_object* v_nBytes_33_, lean_object* v___x_34_, lean_object* v_a_35_, lean_object* v___y_36_){
_start:
{
lean_object* v_res_37_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(v_nBytes_33_, v___x_34_, v_a_35_);
v_res_37_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_37_, 0, _res.v0);
}
lean_dec(v_nBytes_33_);
return v_res_37_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(lean_object* v_h_38_, lean_object* v_nBytes_39_){
_start:
{
lean_object* v_read_41_; size_t v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v_read_41_ = lean_ctor_get(v_h_38_, 1);
lean_inc_ref_n(v_read_41_, 2);
lean_dec_ref(v_h_38_);
v___x_42_ = lean_usize_of_nat(v_nBytes_39_);
v___x_43_ = lean_box_usize(v___x_42_);
v___x_44_ = lean_apply_2(v_read_41_, v___x_43_, lean_box(0));
if (lean_ptr_tag(v___x_44_) == 0)
{
lean_object* v_a_45_; 
v_a_45_ = lean_ctor_get(v___x_44_, 0);
lean_inc(v_a_45_);
lean_dec_ref_known(v___x_44_, 1);
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(v_nBytes_39_, v_read_41_, v_a_45_);
}
else
{
lean_dec_ref(v_read_41_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_44_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_44_);
lean_dec_ref(v___x_44_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly___boxed(lean_object* v_h_48_, lean_object* v_nBytes_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(v_h_48_, v_nBytes_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v_nBytes_49_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0(lean_object* v_nBytes_52_, lean_object* v___x_53_, lean_object* v_inst_54_, lean_object* v_a_55_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___redArg(v_nBytes_52_, v___x_53_, v_a_55_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0___boxed(lean_object* v_nBytes_59_, lean_object* v___x_60_, lean_object* v_inst_61_, lean_object* v_a_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly_spec__0(v_nBytes_59_, v___x_60_, v_inst_61_, v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_nBytes_59_);
return v_res_64_;
}
}
static lean_object* _init_l_Lean_IO_FS_Stream_readUTF8___closed__1(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = ((lean_object*)(l_Lean_IO_FS_Stream_readUTF8___closed__0));
v___x_67_ = lean_mk_io_user_error(v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readUTF8(lean_object* v_h_68_, lean_object* v_nBytes_69_){
_start:
{
lean_object* v___y_71_; uint8_t v___y_72_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(v_h_68_, v_nBytes_69_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
if (v___y_72_ == 0)
{
uint8_t v___x_73_; 
v___x_73_ = lean_string_validate_utf8(v___y_71_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
lean_dec(v___y_71_);
v___x_74_ = lean_obj_once(&l_Lean_IO_FS_Stream_readUTF8___closed__1, &l_Lean_IO_FS_Stream_readUTF8___closed__1_once, _init_l_Lean_IO_FS_Stream_readUTF8___closed__1);
v_tag_75_ = 1;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
else
{
lean_object* v___x_76_; uint8_t v_tag_77_; 
v___x_76_ = lean_string_from_utf8_unchecked(v___y_71_);
v_tag_77_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_77_};
return _res;
}
}
else
{
uint8_t v_tag_78_; 
v_tag_78_ = 1;
struct lean_results_1 _res = {v___y_71_, v_tag_78_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readUTF8___boxed(lean_object* v_h_79_, lean_object* v_nBytes_80_, lean_object* v_a_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readUTF8(v_h_79_, v_nBytes_80_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v_nBytes_80_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(lean_object* v_e_83_){
_start:
{
if (lean_ptr_tag(v_e_83_) == 0)
{
lean_object* v_a_85_; lean_object* v___x_86_; uint8_t v_tag_87_; 
v_a_85_ = lean_ctor_get(v_e_83_, 0);
lean_inc(v_a_85_);
lean_dec_ref_known(v_e_83_, 1);
v___x_86_ = lean_mk_io_user_error(v_a_85_);
v_tag_87_ = 1;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
else
{
lean_object* v_a_88_; uint8_t v_tag_89_; 
v_a_88_ = lean_ctor_get(v_e_83_, 0);
lean_inc(v_a_88_);
lean_dec_ref_known(v_e_83_, 1);
v_tag_89_ = 0;
struct lean_results_1 _res = {v_a_88_, v_tag_89_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg___boxed(lean_object* v_e_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(v_e_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0(lean_object* v_00_u03b1_93_, lean_object* v_e_94_){
_start:
{
return l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(v_e_94_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___boxed(lean_object* v_00_u03b1_98_, lean_object* v_e_99_, lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0(v_00_u03b1_98_, v_e_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_readJson(lean_object* v_h_102_, lean_object* v_nBytes_103_){
_start:
{
lean_object* v___y_105_; uint8_t v___y_106_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Json_Stream_0__Lean_IO_FS_Stream_readExactly(v_h_102_, v_nBytes_103_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
if (v___y_106_ == 0)
{
uint8_t v___x_107_; 
v___x_107_ = lean_string_validate_utf8(v___y_105_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; uint8_t v_tag_109_; 
lean_dec(v___y_105_);
v___x_108_ = lean_obj_once(&l_Lean_IO_FS_Stream_readUTF8___closed__1, &l_Lean_IO_FS_Stream_readUTF8___closed__1_once, _init_l_Lean_IO_FS_Stream_readUTF8___closed__1);
v_tag_109_ = 1;
struct lean_results_1 _res = {v___x_108_, v_tag_109_};
return _res;
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = lean_string_from_utf8_unchecked(v___y_105_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v___x_110_);
v___x_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_111_, 0, _res.v0);
}
return l_IO_ofExcept___at___00Lean_IO_FS_Stream_readJson_spec__0___redArg(v___x_111_);
}
}
else
{
uint8_t v_tag_114_; 
v_tag_114_ = 1;
struct lean_results_1 _res = {v___y_105_, v_tag_114_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_readJson___boxed(lean_object* v_h_115_, lean_object* v_nBytes_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_readJson(v_h_115_, v_nBytes_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v_nBytes_116_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IO_FS_Stream_writeJson(lean_object* v_h_119_, lean_object* v_j_120_){
_start:
{
lean_object* v_flush_122_; lean_object* v_putStr_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v_flush_122_ = lean_ctor_get(v_h_119_, 0);
lean_inc_ref(v_flush_122_);
v_putStr_123_ = lean_ctor_get(v_h_119_, 4);
lean_inc_ref(v_putStr_123_);
lean_dec_ref(v_h_119_);
v___x_124_ = l_Lean_Json_compress(v_j_120_);
v___x_125_ = lean_apply_2(v_putStr_123_, v___x_124_, lean_box(0));
if (lean_ptr_tag(v___x_125_) == 0)
{
lean_object* v___x_126_; 
lean_dec_ref_known(v___x_125_, 1);
v___x_126_ = lean_apply_1(v_flush_122_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_126_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_126_);
lean_dec_ref(v___x_126_);
return _res;
}
else
{
lean_dec_ref(v_flush_122_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_125_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_125_);
lean_dec_ref(v___x_125_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IO_FS_Stream_writeJson___boxed(lean_object* v_h_127_, lean_object* v_j_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_IO_FS_Stream_writeJson(v_h_127_, v_j_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
return v_res_130_;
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
