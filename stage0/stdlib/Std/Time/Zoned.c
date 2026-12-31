// Lean compiler output
// Module: Std.Time.Zoned
// Imports: public import Std.Time.Zoned.ZoneRules public import Std.Time.Zoned.Database public import Std.Time.DateTime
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Std_Time_Duration_ofNanoseconds(lean_object*);
lean_object* l_Std_Time_PlainDateTime_ofWallTime(lean_object*);
lean_object* lean_get_current_time();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Time_Database_defaultGetLocalZoneRules();
lean_object* l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_LocalTimeType_getTimeZone(lean_object*);
lean_object* l_Std_Time_PlainDateTime_toWallTime(lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_timezoneAt(lean_object*, lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
extern lean_object* l_Std_Time_PlainTime_midnight;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Std_Time_Database_defaultGetZoneRules(lean_object*);
static lean_once_cell_t l_Std_Time_PlainDateTime_now___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDateTime_now___closed__0;
static lean_once_cell_t l_Std_Time_PlainDateTime_now___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_PlainDateTime_now___closed__1;
LEAN_EXPORT struct lean_results_1 l_Std_Time_PlainDateTime_now();
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_now___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_PlainDate_now();
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_now___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_PlainTime_now();
LEAN_EXPORT lean_object* l_Std_Time_PlainTime_now___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_now___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_now___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_DateTime_now();
LEAN_EXPORT lean_object* l_Std_Time_DateTime_now___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_DateTime_nowAt(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_nowAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDate___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDate___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_DateTime_ofLocalDate___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_DateTime_ofLocalDate___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDate(lean_object*, lean_object*);
static const lean_array_object l_Std_Time_DateTime_ofLocalDateWithZone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Time_DateTime_ofLocalDateWithZone___closed__0 = (const lean_object*)&l_Std_Time_DateTime_ofLocalDateWithZone___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDateWithZone(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDateWithZone___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainDate(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainDate___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainTime(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainTime___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_of___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_of___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_DateTime_of(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_DateTime_of___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_toTimestamp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_toTimestampWithZone(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_toTimestampWithZone___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toTimestamp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toTimestampWithZone(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toTimestampWithZone___boxed(lean_object*, lean_object*);
static lean_object* _init_l_Std_Time_PlainDateTime_now___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Std_Time_PlainDateTime_now___closed__1(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(1000000000u);
v___x_4_ = lean_nat_to_int(v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_PlainDateTime_now(){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_get_current_time();
if (lean_ptr_tag(v___x_6_) == 0)
{
lean_object* v_a_7_; lean_object* v___y_8_; uint8_t v___y_9_; 
v_a_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc(v_a_7_);
lean_dec_ref_known(v___x_6_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetLocalZoneRules();
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v_offset_12_; lean_object* v_second_13_; lean_object* v_nano_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v_nanos_18_; lean_object* v___x_19_; lean_object* v_nanos_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v_tag_24_; 
v___x_10_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(v___y_8_, v_a_7_);
v___x_11_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v___x_10_);
lean_dec_ref(v___x_10_);
v_offset_12_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_offset_12_);
lean_dec_ref(v___x_11_);
v_second_13_ = lean_ctor_get(v_a_7_, 0);
lean_inc(v_second_13_);
v_nano_14_ = lean_ctor_get(v_a_7_, 1);
lean_inc(v_nano_14_);
lean_dec(v_a_7_);
v___x_15_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__0, &l_Std_Time_PlainDateTime_now___closed__0_once, _init_l_Std_Time_PlainDateTime_now___closed__0);
v___x_16_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_17_ = lean_int_mul(v_second_13_, v___x_16_);
lean_dec(v_second_13_);
v_nanos_18_ = lean_int_add(v___x_17_, v_nano_14_);
lean_dec(v_nano_14_);
lean_dec(v___x_17_);
v___x_19_ = lean_int_mul(v_offset_12_, v___x_16_);
lean_dec(v_offset_12_);
v_nanos_20_ = lean_int_add(v___x_19_, v___x_15_);
lean_dec(v___x_19_);
v___x_21_ = lean_int_add(v_nanos_18_, v_nanos_20_);
lean_dec(v_nanos_20_);
lean_dec(v_nanos_18_);
v___x_22_ = l_Std_Time_Duration_ofNanoseconds(v___x_21_);
lean_dec(v___x_21_);
v___x_23_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_22_);
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
else
{
uint8_t v_tag_25_; 
lean_dec(v_a_7_);
v_tag_25_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_25_};
return _res;
}
}
else
{
lean_object* v_a_26_; uint8_t v_tag_27_; 
v_a_26_ = lean_ctor_get(v___x_6_, 0);
lean_inc(v_a_26_);
lean_dec_ref_known(v___x_6_, 1);
v_tag_27_ = 1;
struct lean_results_1 _res = {v_a_26_, v_tag_27_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_now___boxed(lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Std_Time_PlainDateTime_now();
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_PlainDate_now(){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = lean_get_current_time();
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; lean_object* v___y_33_; uint8_t v___y_34_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
lean_inc(v_a_32_);
lean_dec_ref_known(v___x_31_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetLocalZoneRules();
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
if (v___y_34_ == 0)
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v_offset_37_; lean_object* v_second_38_; lean_object* v_nano_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v_nanos_43_; lean_object* v___x_44_; lean_object* v_nanos_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v_date_49_; uint8_t v_tag_50_; 
v___x_35_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(v___y_33_, v_a_32_);
v___x_36_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v___x_35_);
lean_dec_ref(v___x_35_);
v_offset_37_ = lean_ctor_get(v___x_36_, 0);
lean_inc(v_offset_37_);
lean_dec_ref(v___x_36_);
v_second_38_ = lean_ctor_get(v_a_32_, 0);
lean_inc(v_second_38_);
v_nano_39_ = lean_ctor_get(v_a_32_, 1);
lean_inc(v_nano_39_);
lean_dec(v_a_32_);
v___x_40_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__0, &l_Std_Time_PlainDateTime_now___closed__0_once, _init_l_Std_Time_PlainDateTime_now___closed__0);
v___x_41_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_42_ = lean_int_mul(v_second_38_, v___x_41_);
lean_dec(v_second_38_);
v_nanos_43_ = lean_int_add(v___x_42_, v_nano_39_);
lean_dec(v_nano_39_);
lean_dec(v___x_42_);
v___x_44_ = lean_int_mul(v_offset_37_, v___x_41_);
lean_dec(v_offset_37_);
v_nanos_45_ = lean_int_add(v___x_44_, v___x_40_);
lean_dec(v___x_44_);
v___x_46_ = lean_int_add(v_nanos_43_, v_nanos_45_);
lean_dec(v_nanos_45_);
lean_dec(v_nanos_43_);
v___x_47_ = l_Std_Time_Duration_ofNanoseconds(v___x_46_);
lean_dec(v___x_46_);
v___x_48_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_47_);
v_date_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc_ref(v_date_49_);
lean_dec_ref(v___x_48_);
v_tag_50_ = 0;
struct lean_results_1 _res = {v_date_49_, v_tag_50_};
return _res;
}
else
{
uint8_t v_tag_51_; 
lean_dec(v_a_32_);
v_tag_51_ = 1;
struct lean_results_1 _res = {v___y_33_, v_tag_51_};
return _res;
}
}
else
{
lean_object* v_a_52_; uint8_t v_tag_53_; 
v_a_52_ = lean_ctor_get(v___x_31_, 0);
lean_inc(v_a_52_);
lean_dec_ref_known(v___x_31_, 1);
v_tag_53_ = 1;
struct lean_results_1 _res = {v_a_52_, v_tag_53_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_now___boxed(lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l_Std_Time_PlainDate_now();
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_PlainTime_now(){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = lean_get_current_time();
if (lean_ptr_tag(v___x_57_) == 0)
{
lean_object* v_a_58_; lean_object* v___y_59_; uint8_t v___y_60_; 
v_a_58_ = lean_ctor_get(v___x_57_, 0);
lean_inc(v_a_58_);
lean_dec_ref_known(v___x_57_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetLocalZoneRules();
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
if (v___y_60_ == 0)
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v_offset_63_; lean_object* v_second_64_; lean_object* v_nano_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v_nanos_69_; lean_object* v___x_70_; lean_object* v_nanos_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v_time_75_; uint8_t v_tag_76_; 
v___x_61_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(v___y_59_, v_a_58_);
v___x_62_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v___x_61_);
lean_dec_ref(v___x_61_);
v_offset_63_ = lean_ctor_get(v___x_62_, 0);
lean_inc(v_offset_63_);
lean_dec_ref(v___x_62_);
v_second_64_ = lean_ctor_get(v_a_58_, 0);
lean_inc(v_second_64_);
v_nano_65_ = lean_ctor_get(v_a_58_, 1);
lean_inc(v_nano_65_);
lean_dec(v_a_58_);
v___x_66_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__0, &l_Std_Time_PlainDateTime_now___closed__0_once, _init_l_Std_Time_PlainDateTime_now___closed__0);
v___x_67_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_68_ = lean_int_mul(v_second_64_, v___x_67_);
lean_dec(v_second_64_);
v_nanos_69_ = lean_int_add(v___x_68_, v_nano_65_);
lean_dec(v_nano_65_);
lean_dec(v___x_68_);
v___x_70_ = lean_int_mul(v_offset_63_, v___x_67_);
lean_dec(v_offset_63_);
v_nanos_71_ = lean_int_add(v___x_70_, v___x_66_);
lean_dec(v___x_70_);
v___x_72_ = lean_int_add(v_nanos_69_, v_nanos_71_);
lean_dec(v_nanos_71_);
lean_dec(v_nanos_69_);
v___x_73_ = l_Std_Time_Duration_ofNanoseconds(v___x_72_);
lean_dec(v___x_72_);
v___x_74_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_73_);
v_time_75_ = lean_ctor_get(v___x_74_, 1);
lean_inc_ref(v_time_75_);
lean_dec_ref(v___x_74_);
v_tag_76_ = 0;
struct lean_results_1 _res = {v_time_75_, v_tag_76_};
return _res;
}
else
{
uint8_t v_tag_77_; 
lean_dec(v_a_58_);
v_tag_77_ = 1;
struct lean_results_1 _res = {v___y_59_, v_tag_77_};
return _res;
}
}
else
{
lean_object* v_a_78_; uint8_t v_tag_79_; 
v_a_78_ = lean_ctor_get(v___x_57_, 0);
lean_inc(v_a_78_);
lean_dec_ref_known(v___x_57_, 1);
v_tag_79_ = 1;
struct lean_results_1 _res = {v_a_78_, v_tag_79_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainTime_now___boxed(lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Std_Time_PlainTime_now();
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_now___lam__0(lean_object* v_tz_82_, lean_object* v_a_83_, lean_object* v_x_84_){
_start:
{
lean_object* v_offset_85_; lean_object* v_second_86_; lean_object* v_nano_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v_nanos_91_; lean_object* v___x_92_; lean_object* v_nanos_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v_offset_85_ = lean_ctor_get(v_tz_82_, 0);
v_second_86_ = lean_ctor_get(v_a_83_, 0);
v_nano_87_ = lean_ctor_get(v_a_83_, 1);
v___x_88_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__0, &l_Std_Time_PlainDateTime_now___closed__0_once, _init_l_Std_Time_PlainDateTime_now___closed__0);
v___x_89_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_90_ = lean_int_mul(v_second_86_, v___x_89_);
v_nanos_91_ = lean_int_add(v___x_90_, v_nano_87_);
lean_dec(v___x_90_);
v___x_92_ = lean_int_mul(v_offset_85_, v___x_89_);
v_nanos_93_ = lean_int_add(v___x_92_, v___x_88_);
lean_dec(v___x_92_);
v___x_94_ = lean_int_add(v_nanos_91_, v_nanos_93_);
lean_dec(v_nanos_93_);
lean_dec(v_nanos_91_);
v___x_95_ = l_Std_Time_Duration_ofNanoseconds(v___x_94_);
lean_dec(v___x_94_);
v___x_96_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_now___lam__0___boxed(lean_object* v_tz_97_, lean_object* v_a_98_, lean_object* v_x_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Std_Time_DateTime_now___lam__0(v_tz_97_, v_a_98_, v_x_99_);
lean_dec_ref(v_a_98_);
lean_dec_ref(v_tz_97_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_DateTime_now(){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = lean_get_current_time();
if (lean_ptr_tag(v___x_102_) == 0)
{
lean_object* v_a_103_; lean_object* v___y_104_; uint8_t v___y_105_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_103_);
lean_dec_ref_known(v___x_102_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetLocalZoneRules();
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
if (v___y_105_ == 0)
{
lean_object* v_tz_106_; lean_object* v___f_107_; lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v_tag_110_; 
lean_inc(v___y_104_);
v_tz_106_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___y_104_, v_a_103_);
lean_inc(v_a_103_);
lean_inc_ref(v_tz_106_);
v___f_107_ = lean_alloc_closure((void*)(l_Std_Time_DateTime_now___lam__0___boxed), 3, 2);
lean_closure_set(v___f_107_, 0, v_tz_106_);
lean_closure_set(v___f_107_, 1, v_a_103_);
v___x_108_ = lean_mk_thunk(v___f_107_);
v___x_109_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
lean_ctor_set(v___x_109_, 1, v_a_103_);
lean_ctor_set(v___x_109_, 2, v___y_104_);
lean_ctor_set(v___x_109_, 3, v_tz_106_);
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_109_, v_tag_110_};
return _res;
}
else
{
uint8_t v_tag_111_; 
lean_dec(v_a_103_);
v_tag_111_ = 1;
struct lean_results_1 _res = {v___y_104_, v_tag_111_};
return _res;
}
}
else
{
lean_object* v_a_112_; uint8_t v_tag_113_; 
v_a_112_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_112_);
lean_dec_ref_known(v___x_102_, 1);
v_tag_113_ = 1;
struct lean_results_1 _res = {v_a_112_, v_tag_113_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_now___boxed(lean_object* v_a_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l_Std_Time_DateTime_now();
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_DateTime_nowAt(lean_object* v_id_116_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = lean_get_current_time();
if (lean_ptr_tag(v___x_118_) == 0)
{
lean_object* v_a_119_; lean_object* v___y_120_; uint8_t v___y_121_; 
v_a_119_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_a_119_);
lean_dec_ref_known(v___x_118_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetZoneRules(v_id_116_);
v___y_120_ = _res.v0;
v___y_121_ = _res.v1;
}
if (v___y_121_ == 0)
{
lean_object* v_tz_122_; lean_object* v___f_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v_tag_126_; 
lean_inc(v___y_120_);
v_tz_122_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___y_120_, v_a_119_);
lean_inc(v_a_119_);
lean_inc_ref(v_tz_122_);
v___f_123_ = lean_alloc_closure((void*)(l_Std_Time_DateTime_now___lam__0___boxed), 3, 2);
lean_closure_set(v___f_123_, 0, v_tz_122_);
lean_closure_set(v___f_123_, 1, v_a_119_);
v___x_124_ = lean_mk_thunk(v___f_123_);
v___x_125_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v_a_119_);
lean_ctor_set(v___x_125_, 2, v___y_120_);
lean_ctor_set(v___x_125_, 3, v_tz_122_);
v_tag_126_ = 0;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
else
{
uint8_t v_tag_127_; 
lean_dec(v_a_119_);
v_tag_127_ = 1;
struct lean_results_1 _res = {v___y_120_, v_tag_127_};
return _res;
}
}
else
{
lean_object* v_a_128_; uint8_t v_tag_129_; 
lean_dec_ref(v_id_116_);
v_a_128_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_118_, 1);
v_tag_129_ = 1;
struct lean_results_1 _res = {v_a_128_, v_tag_129_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_nowAt___boxed(lean_object* v_id_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l_Std_Time_DateTime_nowAt(v_id_130_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDate___lam__0(lean_object* v___x_133_, lean_object* v_x_134_){
_start:
{
lean_inc_ref(v___x_133_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDate___lam__0___boxed(lean_object* v___x_135_, lean_object* v_x_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Std_Time_DateTime_ofLocalDate___lam__0(v___x_135_, v_x_136_);
lean_dec_ref(v___x_135_);
return v_res_137_;
}
}
static lean_object* _init_l_Std_Time_DateTime_ofLocalDate___closed__0(void){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__0, &l_Std_Time_PlainDateTime_now___closed__0_once, _init_l_Std_Time_PlainDateTime_now___closed__0);
v___x_139_ = lean_int_neg(v___x_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDate(lean_object* v_pd_140_, lean_object* v_zr_141_){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v_wt_144_; lean_object* v_ltt_145_; lean_object* v_tz_146_; lean_object* v_offset_147_; lean_object* v_second_148_; lean_object* v_nano_149_; lean_object* v___f_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v_nanos_156_; lean_object* v___x_157_; lean_object* v_nanos_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_142_ = l_Std_Time_PlainTime_midnight;
v___x_143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_143_, 0, v_pd_140_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
lean_inc_ref(v___x_143_);
v_wt_144_ = l_Std_Time_PlainDateTime_toWallTime(v___x_143_);
lean_inc_ref(v_zr_141_);
v_ltt_145_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v_zr_141_, v_wt_144_);
v_tz_146_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_145_);
lean_dec_ref(v_ltt_145_);
v_offset_147_ = lean_ctor_get(v_tz_146_, 0);
v_second_148_ = lean_ctor_get(v_wt_144_, 0);
lean_inc(v_second_148_);
v_nano_149_ = lean_ctor_get(v_wt_144_, 1);
lean_inc(v_nano_149_);
lean_dec_ref(v_wt_144_);
v___f_150_ = lean_alloc_closure((void*)(l_Std_Time_DateTime_ofLocalDate___lam__0___boxed), 2, 1);
lean_closure_set(v___f_150_, 0, v___x_143_);
v___x_151_ = lean_mk_thunk(v___f_150_);
v___x_152_ = lean_int_neg(v_offset_147_);
v___x_153_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_154_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_155_ = lean_int_mul(v_second_148_, v___x_154_);
lean_dec(v_second_148_);
v_nanos_156_ = lean_int_add(v___x_155_, v_nano_149_);
lean_dec(v_nano_149_);
lean_dec(v___x_155_);
v___x_157_ = lean_int_mul(v___x_152_, v___x_154_);
lean_dec(v___x_152_);
v_nanos_158_ = lean_int_add(v___x_157_, v___x_153_);
lean_dec(v___x_157_);
v___x_159_ = lean_int_add(v_nanos_156_, v_nanos_158_);
lean_dec(v_nanos_158_);
lean_dec(v_nanos_156_);
v___x_160_ = l_Std_Time_Duration_ofNanoseconds(v___x_159_);
lean_dec(v___x_159_);
v___x_161_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_161_, 0, v___x_151_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
lean_ctor_set(v___x_161_, 2, v_zr_141_);
lean_ctor_set(v___x_161_, 3, v_tz_146_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDateWithZone(lean_object* v_pd_164_, lean_object* v_zr_165_){
_start:
{
lean_object* v_offset_166_; lean_object* v_name_167_; lean_object* v_abbreviation_168_; uint8_t v_isDST_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; uint8_t v___x_173_; lean_object* v_ltt_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v_wt_178_; lean_object* v_ltt_179_; lean_object* v_tz_180_; lean_object* v_offset_181_; lean_object* v_second_182_; lean_object* v_nano_183_; lean_object* v___f_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v_nanos_190_; lean_object* v___x_191_; lean_object* v_nanos_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v_offset_166_ = lean_ctor_get(v_zr_165_, 0);
v_name_167_ = lean_ctor_get(v_zr_165_, 1);
v_abbreviation_168_ = lean_ctor_get(v_zr_165_, 2);
v_isDST_169_ = lean_ctor_get_uint8(v_zr_165_, sizeof(void*)*3);
v___x_170_ = l_Std_Time_PlainTime_midnight;
v___x_171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_171_, 0, v_pd_164_);
lean_ctor_set(v___x_171_, 1, v___x_170_);
v___x_172_ = 0;
v___x_173_ = 1;
lean_inc_ref(v_name_167_);
lean_inc_ref(v_abbreviation_168_);
lean_inc(v_offset_166_);
v_ltt_174_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_ltt_174_, 0, v_offset_166_);
lean_ctor_set(v_ltt_174_, 1, v_abbreviation_168_);
lean_ctor_set(v_ltt_174_, 2, v_name_167_);
lean_ctor_set_uint8(v_ltt_174_, sizeof(void*)*3, v_isDST_169_);
lean_ctor_set_uint8(v_ltt_174_, sizeof(void*)*3 + 1, v___x_172_);
lean_ctor_set_uint8(v_ltt_174_, sizeof(void*)*3 + 2, v___x_173_);
v___x_175_ = ((lean_object*)(l_Std_Time_DateTime_ofLocalDateWithZone___closed__0));
v___x_176_ = lean_box(0);
v___x_177_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_177_, 0, v_ltt_174_);
lean_ctor_set(v___x_177_, 1, v___x_175_);
lean_ctor_set(v___x_177_, 2, v___x_176_);
lean_inc_ref(v___x_171_);
v_wt_178_ = l_Std_Time_PlainDateTime_toWallTime(v___x_171_);
lean_inc_ref(v___x_177_);
v_ltt_179_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v___x_177_, v_wt_178_);
v_tz_180_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_179_);
lean_dec_ref(v_ltt_179_);
v_offset_181_ = lean_ctor_get(v_tz_180_, 0);
v_second_182_ = lean_ctor_get(v_wt_178_, 0);
lean_inc(v_second_182_);
v_nano_183_ = lean_ctor_get(v_wt_178_, 1);
lean_inc(v_nano_183_);
lean_dec_ref(v_wt_178_);
v___f_184_ = lean_alloc_closure((void*)(l_Std_Time_DateTime_ofLocalDate___lam__0___boxed), 2, 1);
lean_closure_set(v___f_184_, 0, v___x_171_);
v___x_185_ = lean_mk_thunk(v___f_184_);
v___x_186_ = lean_int_neg(v_offset_181_);
v___x_187_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_188_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_189_ = lean_int_mul(v_second_182_, v___x_188_);
lean_dec(v_second_182_);
v_nanos_190_ = lean_int_add(v___x_189_, v_nano_183_);
lean_dec(v_nano_183_);
lean_dec(v___x_189_);
v___x_191_ = lean_int_mul(v___x_186_, v___x_188_);
lean_dec(v___x_186_);
v_nanos_192_ = lean_int_add(v___x_191_, v___x_187_);
lean_dec(v___x_191_);
v___x_193_ = lean_int_add(v_nanos_190_, v_nanos_192_);
lean_dec(v_nanos_192_);
lean_dec(v_nanos_190_);
v___x_194_ = l_Std_Time_Duration_ofNanoseconds(v___x_193_);
lean_dec(v___x_193_);
v___x_195_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_195_, 0, v___x_185_);
lean_ctor_set(v___x_195_, 1, v___x_194_);
lean_ctor_set(v___x_195_, 2, v___x_177_);
lean_ctor_set(v___x_195_, 3, v_tz_180_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_ofLocalDateWithZone___boxed(lean_object* v_pd_196_, lean_object* v_zr_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_Std_Time_DateTime_ofLocalDateWithZone(v_pd_196_, v_zr_197_);
lean_dec_ref(v_zr_197_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainDate(lean_object* v_dt_199_){
_start:
{
lean_object* v_date_200_; lean_object* v___x_201_; lean_object* v_date_202_; 
v_date_200_ = lean_ctor_get(v_dt_199_, 0);
v___x_201_ = lean_thunk_get_own(v_date_200_);
v_date_202_ = lean_ctor_get(v___x_201_, 0);
lean_inc_ref(v_date_202_);
lean_dec(v___x_201_);
return v_date_202_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainDate___boxed(lean_object* v_dt_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l_Std_Time_DateTime_toPlainDate(v_dt_203_);
lean_dec_ref(v_dt_203_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainTime(lean_object* v_dt_205_){
_start:
{
lean_object* v_date_206_; lean_object* v___x_207_; lean_object* v_time_208_; 
v_date_206_ = lean_ctor_get(v_dt_205_, 0);
v___x_207_ = lean_thunk_get_own(v_date_206_);
v_time_208_ = lean_ctor_get(v___x_207_, 1);
lean_inc_ref(v_time_208_);
lean_dec(v___x_207_);
return v_time_208_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_toPlainTime___boxed(lean_object* v_dt_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Std_Time_DateTime_toPlainTime(v_dt_209_);
lean_dec_ref(v_dt_209_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_of___lam__0(lean_object* v_pdt_211_, lean_object* v_x_212_){
_start:
{
lean_inc_ref(v_pdt_211_);
return v_pdt_211_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_of___lam__0___boxed(lean_object* v_pdt_213_, lean_object* v_x_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_Time_DateTime_of___lam__0(v_pdt_213_, v_x_214_);
lean_dec_ref(v_pdt_213_);
return v_res_215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_DateTime_of(lean_object* v_pdt_216_, lean_object* v_id_217_){
_start:
{
lean_object* v___f_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
lean_inc_ref(v_pdt_216_);
v___f_219_ = lean_alloc_closure((void*)(l_Std_Time_DateTime_of___lam__0___boxed), 2, 1);
lean_closure_set(v___f_219_, 0, v_pdt_216_);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetZoneRules(v_id_217_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v_wt_222_; lean_object* v_ltt_223_; lean_object* v_tz_224_; lean_object* v_offset_225_; lean_object* v_second_226_; lean_object* v_nano_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v_nanos_233_; lean_object* v___x_234_; lean_object* v_nanos_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v_tag_239_; 
v_wt_222_ = l_Std_Time_PlainDateTime_toWallTime(v_pdt_216_);
lean_inc(v___y_220_);
v_ltt_223_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v___y_220_, v_wt_222_);
v_tz_224_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_223_);
lean_dec_ref(v_ltt_223_);
v_offset_225_ = lean_ctor_get(v_tz_224_, 0);
v_second_226_ = lean_ctor_get(v_wt_222_, 0);
lean_inc(v_second_226_);
v_nano_227_ = lean_ctor_get(v_wt_222_, 1);
lean_inc(v_nano_227_);
lean_dec_ref(v_wt_222_);
v___x_228_ = lean_mk_thunk(v___f_219_);
v___x_229_ = lean_int_neg(v_offset_225_);
v___x_230_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_231_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_232_ = lean_int_mul(v_second_226_, v___x_231_);
lean_dec(v_second_226_);
v_nanos_233_ = lean_int_add(v___x_232_, v_nano_227_);
lean_dec(v_nano_227_);
lean_dec(v___x_232_);
v___x_234_ = lean_int_mul(v___x_229_, v___x_231_);
lean_dec(v___x_229_);
v_nanos_235_ = lean_int_add(v___x_234_, v___x_230_);
lean_dec(v___x_234_);
v___x_236_ = lean_int_add(v_nanos_233_, v_nanos_235_);
lean_dec(v_nanos_235_);
lean_dec(v_nanos_233_);
v___x_237_ = l_Std_Time_Duration_ofNanoseconds(v___x_236_);
lean_dec(v___x_236_);
v___x_238_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_238_, 0, v___x_228_);
lean_ctor_set(v___x_238_, 1, v___x_237_);
lean_ctor_set(v___x_238_, 2, v___y_220_);
lean_ctor_set(v___x_238_, 3, v_tz_224_);
v_tag_239_ = 0;
struct lean_results_1 _res = {v___x_238_, v_tag_239_};
return _res;
}
else
{
uint8_t v_tag_240_; 
lean_dec_ref(v___f_219_);
lean_dec_ref(v_pdt_216_);
v_tag_240_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_240_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_DateTime_of___boxed(lean_object* v_pdt_241_, lean_object* v_id_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l_Std_Time_DateTime_of(v_pdt_241_, v_id_242_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_toTimestamp(lean_object* v_pdt_245_, lean_object* v_zr_246_){
_start:
{
lean_object* v_wt_247_; lean_object* v_ltt_248_; lean_object* v_tz_249_; lean_object* v_offset_250_; lean_object* v_second_251_; lean_object* v_nano_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v_nanos_257_; lean_object* v___x_258_; lean_object* v_nanos_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v_wt_247_ = l_Std_Time_PlainDateTime_toWallTime(v_pdt_245_);
v_ltt_248_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v_zr_246_, v_wt_247_);
v_tz_249_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_248_);
lean_dec_ref(v_ltt_248_);
v_offset_250_ = lean_ctor_get(v_tz_249_, 0);
lean_inc(v_offset_250_);
lean_dec_ref(v_tz_249_);
v_second_251_ = lean_ctor_get(v_wt_247_, 0);
lean_inc(v_second_251_);
v_nano_252_ = lean_ctor_get(v_wt_247_, 1);
lean_inc(v_nano_252_);
lean_dec_ref(v_wt_247_);
v___x_253_ = lean_int_neg(v_offset_250_);
lean_dec(v_offset_250_);
v___x_254_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_255_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_256_ = lean_int_mul(v_second_251_, v___x_255_);
lean_dec(v_second_251_);
v_nanos_257_ = lean_int_add(v___x_256_, v_nano_252_);
lean_dec(v_nano_252_);
lean_dec(v___x_256_);
v___x_258_ = lean_int_mul(v___x_253_, v___x_255_);
lean_dec(v___x_253_);
v_nanos_259_ = lean_int_add(v___x_258_, v___x_254_);
lean_dec(v___x_258_);
v___x_260_ = lean_int_add(v_nanos_257_, v_nanos_259_);
lean_dec(v_nanos_259_);
lean_dec(v_nanos_257_);
v___x_261_ = l_Std_Time_Duration_ofNanoseconds(v___x_260_);
lean_dec(v___x_260_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_toTimestampWithZone(lean_object* v_pdt_262_, lean_object* v_tz_263_){
_start:
{
lean_object* v_offset_264_; lean_object* v_name_265_; lean_object* v_abbreviation_266_; uint8_t v_isDST_267_; uint8_t v___x_268_; uint8_t v___x_269_; lean_object* v_ltt_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v_wt_274_; lean_object* v_ltt_275_; lean_object* v_tz_276_; lean_object* v_offset_277_; lean_object* v_second_278_; lean_object* v_nano_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v_nanos_284_; lean_object* v___x_285_; lean_object* v_nanos_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v_offset_264_ = lean_ctor_get(v_tz_263_, 0);
v_name_265_ = lean_ctor_get(v_tz_263_, 1);
v_abbreviation_266_ = lean_ctor_get(v_tz_263_, 2);
v_isDST_267_ = lean_ctor_get_uint8(v_tz_263_, sizeof(void*)*3);
v___x_268_ = 0;
v___x_269_ = 1;
lean_inc_ref(v_name_265_);
lean_inc_ref(v_abbreviation_266_);
lean_inc(v_offset_264_);
v_ltt_270_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_ltt_270_, 0, v_offset_264_);
lean_ctor_set(v_ltt_270_, 1, v_abbreviation_266_);
lean_ctor_set(v_ltt_270_, 2, v_name_265_);
lean_ctor_set_uint8(v_ltt_270_, sizeof(void*)*3, v_isDST_267_);
lean_ctor_set_uint8(v_ltt_270_, sizeof(void*)*3 + 1, v___x_268_);
lean_ctor_set_uint8(v_ltt_270_, sizeof(void*)*3 + 2, v___x_269_);
v___x_271_ = ((lean_object*)(l_Std_Time_DateTime_ofLocalDateWithZone___closed__0));
v___x_272_ = lean_box(0);
v___x_273_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_273_, 0, v_ltt_270_);
lean_ctor_set(v___x_273_, 1, v___x_271_);
lean_ctor_set(v___x_273_, 2, v___x_272_);
v_wt_274_ = l_Std_Time_PlainDateTime_toWallTime(v_pdt_262_);
v_ltt_275_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v___x_273_, v_wt_274_);
v_tz_276_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_275_);
lean_dec_ref(v_ltt_275_);
v_offset_277_ = lean_ctor_get(v_tz_276_, 0);
lean_inc(v_offset_277_);
lean_dec_ref(v_tz_276_);
v_second_278_ = lean_ctor_get(v_wt_274_, 0);
lean_inc(v_second_278_);
v_nano_279_ = lean_ctor_get(v_wt_274_, 1);
lean_inc(v_nano_279_);
lean_dec_ref(v_wt_274_);
v___x_280_ = lean_int_neg(v_offset_277_);
lean_dec(v_offset_277_);
v___x_281_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_282_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_283_ = lean_int_mul(v_second_278_, v___x_282_);
lean_dec(v_second_278_);
v_nanos_284_ = lean_int_add(v___x_283_, v_nano_279_);
lean_dec(v_nano_279_);
lean_dec(v___x_283_);
v___x_285_ = lean_int_mul(v___x_280_, v___x_282_);
lean_dec(v___x_280_);
v_nanos_286_ = lean_int_add(v___x_285_, v___x_281_);
lean_dec(v___x_285_);
v___x_287_ = lean_int_add(v_nanos_284_, v_nanos_286_);
lean_dec(v_nanos_286_);
lean_dec(v_nanos_284_);
v___x_288_ = l_Std_Time_Duration_ofNanoseconds(v___x_287_);
lean_dec(v___x_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDateTime_toTimestampWithZone___boxed(lean_object* v_pdt_289_, lean_object* v_tz_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l_Std_Time_PlainDateTime_toTimestampWithZone(v_pdt_289_, v_tz_290_);
lean_dec_ref(v_tz_290_);
return v_res_291_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toTimestamp(lean_object* v_dt_292_, lean_object* v_zr_293_){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v_wt_296_; lean_object* v_ltt_297_; lean_object* v_tz_298_; lean_object* v_offset_299_; lean_object* v_second_300_; lean_object* v_nano_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v_nanos_306_; lean_object* v___x_307_; lean_object* v_nanos_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_294_ = l_Std_Time_PlainTime_midnight;
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v_dt_292_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
v_wt_296_ = l_Std_Time_PlainDateTime_toWallTime(v___x_295_);
v_ltt_297_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v_zr_293_, v_wt_296_);
v_tz_298_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_297_);
lean_dec_ref(v_ltt_297_);
v_offset_299_ = lean_ctor_get(v_tz_298_, 0);
lean_inc(v_offset_299_);
lean_dec_ref(v_tz_298_);
v_second_300_ = lean_ctor_get(v_wt_296_, 0);
lean_inc(v_second_300_);
v_nano_301_ = lean_ctor_get(v_wt_296_, 1);
lean_inc(v_nano_301_);
lean_dec_ref(v_wt_296_);
v___x_302_ = lean_int_neg(v_offset_299_);
lean_dec(v_offset_299_);
v___x_303_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_304_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_305_ = lean_int_mul(v_second_300_, v___x_304_);
lean_dec(v_second_300_);
v_nanos_306_ = lean_int_add(v___x_305_, v_nano_301_);
lean_dec(v_nano_301_);
lean_dec(v___x_305_);
v___x_307_ = lean_int_mul(v___x_302_, v___x_304_);
lean_dec(v___x_302_);
v_nanos_308_ = lean_int_add(v___x_307_, v___x_303_);
lean_dec(v___x_307_);
v___x_309_ = lean_int_add(v_nanos_306_, v_nanos_308_);
lean_dec(v_nanos_308_);
lean_dec(v_nanos_306_);
v___x_310_ = l_Std_Time_Duration_ofNanoseconds(v___x_309_);
lean_dec(v___x_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toTimestampWithZone(lean_object* v_dt_311_, lean_object* v_tz_312_){
_start:
{
lean_object* v_offset_313_; lean_object* v_name_314_; lean_object* v_abbreviation_315_; uint8_t v_isDST_316_; lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; uint8_t v___x_320_; lean_object* v_ltt_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v_wt_325_; lean_object* v_ltt_326_; lean_object* v_tz_327_; lean_object* v_offset_328_; lean_object* v_second_329_; lean_object* v_nano_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v_nanos_335_; lean_object* v___x_336_; lean_object* v_nanos_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v_offset_313_ = lean_ctor_get(v_tz_312_, 0);
v_name_314_ = lean_ctor_get(v_tz_312_, 1);
v_abbreviation_315_ = lean_ctor_get(v_tz_312_, 2);
v_isDST_316_ = lean_ctor_get_uint8(v_tz_312_, sizeof(void*)*3);
v___x_317_ = l_Std_Time_PlainTime_midnight;
v___x_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_318_, 0, v_dt_311_);
lean_ctor_set(v___x_318_, 1, v___x_317_);
v___x_319_ = 0;
v___x_320_ = 1;
lean_inc_ref(v_name_314_);
lean_inc_ref(v_abbreviation_315_);
lean_inc(v_offset_313_);
v_ltt_321_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_ltt_321_, 0, v_offset_313_);
lean_ctor_set(v_ltt_321_, 1, v_abbreviation_315_);
lean_ctor_set(v_ltt_321_, 2, v_name_314_);
lean_ctor_set_uint8(v_ltt_321_, sizeof(void*)*3, v_isDST_316_);
lean_ctor_set_uint8(v_ltt_321_, sizeof(void*)*3 + 1, v___x_319_);
lean_ctor_set_uint8(v_ltt_321_, sizeof(void*)*3 + 2, v___x_320_);
v___x_322_ = ((lean_object*)(l_Std_Time_DateTime_ofLocalDateWithZone___closed__0));
v___x_323_ = lean_box(0);
v___x_324_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_324_, 0, v_ltt_321_);
lean_ctor_set(v___x_324_, 1, v___x_322_);
lean_ctor_set(v___x_324_, 2, v___x_323_);
v_wt_325_ = l_Std_Time_PlainDateTime_toWallTime(v___x_318_);
v_ltt_326_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForWallTime(v___x_324_, v_wt_325_);
v_tz_327_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v_ltt_326_);
lean_dec_ref(v_ltt_326_);
v_offset_328_ = lean_ctor_get(v_tz_327_, 0);
lean_inc(v_offset_328_);
lean_dec_ref(v_tz_327_);
v_second_329_ = lean_ctor_get(v_wt_325_, 0);
lean_inc(v_second_329_);
v_nano_330_ = lean_ctor_get(v_wt_325_, 1);
lean_inc(v_nano_330_);
lean_dec_ref(v_wt_325_);
v___x_331_ = lean_int_neg(v_offset_328_);
lean_dec(v_offset_328_);
v___x_332_ = lean_obj_once(&l_Std_Time_DateTime_ofLocalDate___closed__0, &l_Std_Time_DateTime_ofLocalDate___closed__0_once, _init_l_Std_Time_DateTime_ofLocalDate___closed__0);
v___x_333_ = lean_obj_once(&l_Std_Time_PlainDateTime_now___closed__1, &l_Std_Time_PlainDateTime_now___closed__1_once, _init_l_Std_Time_PlainDateTime_now___closed__1);
v___x_334_ = lean_int_mul(v_second_329_, v___x_333_);
lean_dec(v_second_329_);
v_nanos_335_ = lean_int_add(v___x_334_, v_nano_330_);
lean_dec(v_nano_330_);
lean_dec(v___x_334_);
v___x_336_ = lean_int_mul(v___x_331_, v___x_333_);
lean_dec(v___x_331_);
v_nanos_337_ = lean_int_add(v___x_336_, v___x_332_);
lean_dec(v___x_336_);
v___x_338_ = lean_int_add(v_nanos_335_, v_nanos_337_);
lean_dec(v_nanos_337_);
lean_dec(v_nanos_335_);
v___x_339_ = l_Std_Time_Duration_ofNanoseconds(v___x_338_);
lean_dec(v___x_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_PlainDate_toTimestampWithZone___boxed(lean_object* v_dt_340_, lean_object* v_tz_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l_Std_Time_PlainDate_toTimestampWithZone(v_dt_340_, v_tz_341_);
lean_dec_ref(v_tz_341_);
return v_res_342_;
}
}
lean_object* runtime_initialize_Std_Time_Zoned_ZoneRules(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_Database(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_DateTime(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Zoned(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Zoned_ZoneRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Zoned(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Zoned_ZoneRules(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_Database(uint8_t builtin);
lean_object* initialize_Std_Time_DateTime(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Zoned(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Zoned_ZoneRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_Database(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Zoned(builtin);
}
#ifdef __cplusplus
}
#endif
