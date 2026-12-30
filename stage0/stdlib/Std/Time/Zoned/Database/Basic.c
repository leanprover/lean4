// Lean compiler output
// Module: Std.Time.Zoned.Database.Basic
// Imports: public import Std.Time.Zoned.ZoneRules public import Std.Time.Zoned.Database.TzIf import Std.Time.Zoned.Database.PosixTz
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_Offset_toIsoString(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Int_instInhabited;
extern lean_object* l_Std_Time_TimeZone_instInhabitedLocalTimeType_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Time_TimeZone_parsePosixTz(lean_object*, uint8_t);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_TimeZone_convertWall(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertWall___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_TimeZone_convertUt(uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertUt___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertLocalTimeType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertLocalTimeType___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Std_Time_TimeZone_convertLocalTimeType_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_TimeZone_convertLocalTimeType_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTransition(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTransition___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "cannot convert transition "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " of the file"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "cannot convert local time "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Time_TimeZone_convertTZifV1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Time_TimeZone_convertTZifV1___closed__0 = (const lean_object*)&l_Std_Time_TimeZone_convertTZifV1___closed__0_value;
static const lean_string_object l_Std_Time_TimeZone_convertTZifV1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "empty transitions for "};
static const lean_object* l_Std_Time_TimeZone_convertTZifV1___closed__1 = (const lean_object*)&l_Std_Time_TimeZone_convertTZifV1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_convertTZifV1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTZifV1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Time_TimeZone_convertTZifV2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Time_TimeZone_convertTZifV2___closed__0 = (const lean_object*)&l_Std_Time_TimeZone_convertTZifV2___closed__0_value;
static const lean_string_object l_Std_Time_TimeZone_convertTZifV2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "failed to parse tzif footer: "};
static const lean_object* l_Std_Time_TimeZone_convertTZifV2___closed__1 = (const lean_object*)&l_Std_Time_TimeZone_convertTZifV2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_convertTZifV2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTZifV2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_convertTZif(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTZif___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_TimeZone_convertWall(uint8_t v_x_1_){
_start:
{
if (v_x_1_ == 0)
{
uint8_t v___x_2_; 
v___x_2_ = 0;
return v___x_2_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertWall___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_18__boxed_5_; uint8_t v_res_6_; lean_object* v_r_7_; 
v_x_18__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Std_Time_TimeZone_convertWall(v_x_18__boxed_5_);
v_r_7_ = lean_box(v_res_6_);
return v_r_7_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_TimeZone_convertUt(uint8_t v_x_8_){
_start:
{
if (v_x_8_ == 0)
{
uint8_t v___x_9_; 
v___x_9_ = 1;
return v___x_9_;
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertUt___boxed(lean_object* v_x_11_){
_start:
{
uint8_t v_x_18__boxed_12_; uint8_t v_res_13_; lean_object* v_r_14_; 
v_x_18__boxed_12_ = lean_unbox(v_x_11_);
v_res_13_ = l_Std_Time_TimeZone_convertUt(v_x_18__boxed_12_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertLocalTimeType(lean_object* v_index_15_, lean_object* v_tz_16_, lean_object* v_identifier_17_){
_start:
{
lean_object* v_localTimeTypes_18_; lean_object* v_abbreviations_19_; lean_object* v_stdWallIndicators_20_; lean_object* v_utLocalIndicators_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v_localTimeTypes_18_ = lean_ctor_get(v_tz_16_, 3);
v_abbreviations_19_ = lean_ctor_get(v_tz_16_, 4);
v_stdWallIndicators_20_ = lean_ctor_get(v_tz_16_, 6);
v_utLocalIndicators_21_ = lean_ctor_get(v_tz_16_, 7);
v___x_22_ = lean_array_get_size(v_localTimeTypes_18_);
v___x_23_ = lean_nat_dec_lt(v_index_15_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; 
lean_dec_ref(v_identifier_17_);
v___x_24_ = lean_box(0);
return v___x_24_;
}
else
{
lean_object* v___x_25_; lean_object* v_gmtOffset_26_; uint8_t v_isDst_27_; uint8_t v___y_29_; lean_object* v___y_30_; uint8_t v___y_31_; lean_object* v___y_36_; uint8_t v___y_37_; lean_object* v___y_44_; lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_25_ = lean_array_fget_borrowed(v_localTimeTypes_18_, v_index_15_);
v_gmtOffset_26_ = lean_ctor_get(v___x_25_, 0);
v_isDst_27_ = lean_ctor_get_uint8(v___x_25_, sizeof(void*)*1);
v___x_49_ = lean_array_get_size(v_abbreviations_19_);
v___x_50_ = lean_nat_dec_lt(v_index_15_, v___x_49_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; 
lean_inc(v_gmtOffset_26_);
v___x_51_ = l_Std_Time_TimeZone_Offset_toIsoString(v_gmtOffset_26_, v___x_23_);
v___y_44_ = v___x_51_;
goto v___jp_43_;
}
else
{
lean_object* v___x_52_; 
v___x_52_ = lean_array_fget_borrowed(v_abbreviations_19_, v_index_15_);
lean_inc(v___x_52_);
v___y_44_ = v___x_52_;
goto v___jp_43_;
}
v___jp_28_:
{
uint8_t v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_32_ = l_Std_Time_TimeZone_convertUt(v___y_31_);
lean_inc(v_gmtOffset_26_);
v___x_33_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_33_, 0, v_gmtOffset_26_);
lean_ctor_set(v___x_33_, 1, v___y_30_);
lean_ctor_set(v___x_33_, 2, v_identifier_17_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*3, v_isDst_27_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*3 + 1, v___y_29_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*3 + 2, v___x_32_);
v___x_34_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
return v___x_34_;
}
v___jp_35_:
{
uint8_t v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_38_ = l_Std_Time_TimeZone_convertWall(v___y_37_);
v___x_39_ = lean_array_get_size(v_utLocalIndicators_21_);
v___x_40_ = lean_nat_dec_lt(v_index_15_, v___x_39_);
if (v___x_40_ == 0)
{
v___y_29_ = v___x_38_;
v___y_30_ = v___y_36_;
v___y_31_ = v___x_23_;
goto v___jp_28_;
}
else
{
lean_object* v___x_41_; uint8_t v___x_42_; 
v___x_41_ = lean_array_fget_borrowed(v_utLocalIndicators_21_, v_index_15_);
v___x_42_ = lean_unbox(v___x_41_);
v___y_29_ = v___x_38_;
v___y_30_ = v___y_36_;
v___y_31_ = v___x_42_;
goto v___jp_28_;
}
}
v___jp_43_:
{
lean_object* v___x_45_; uint8_t v___x_46_; 
v___x_45_ = lean_array_get_size(v_stdWallIndicators_20_);
v___x_46_ = lean_nat_dec_lt(v_index_15_, v___x_45_);
if (v___x_46_ == 0)
{
v___y_36_ = v___y_44_;
v___y_37_ = v___x_23_;
goto v___jp_35_;
}
else
{
lean_object* v___x_47_; uint8_t v___x_48_; 
v___x_47_ = lean_array_fget_borrowed(v_stdWallIndicators_20_, v_index_15_);
v___x_48_ = lean_unbox(v___x_47_);
v___y_36_ = v___y_44_;
v___y_37_ = v___x_48_;
goto v___jp_35_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertLocalTimeType___boxed(lean_object* v_index_53_, lean_object* v_tz_54_, lean_object* v_identifier_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Std_Time_TimeZone_convertLocalTimeType(v_index_53_, v_tz_54_, v_identifier_55_);
lean_dec_ref(v_tz_54_);
lean_dec(v_index_53_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Std_Time_TimeZone_convertLocalTimeType_spec__0_spec__0(lean_object* v_a_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lean_nat_to_int(v_a_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_TimeZone_convertLocalTimeType_spec__0(lean_object* v_a_59_){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_nat_to_int(v_a_59_);
v___x_61_ = l_Rat_ofInt(v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTransition(lean_object* v_times_62_, lean_object* v_index_63_, lean_object* v_tz_64_){
_start:
{
lean_object* v_transitionTimes_65_; lean_object* v_transitionIndices_66_; lean_object* v___x_67_; uint8_t v___x_68_; lean_object* v___x_69_; lean_object* v_time_70_; lean_object* v___x_71_; lean_object* v_indice_72_; uint8_t v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v_transitionTimes_65_ = lean_ctor_get(v_tz_64_, 1);
v_transitionIndices_66_ = lean_ctor_get(v_tz_64_, 2);
v___x_67_ = l_Int_instInhabited;
v___x_68_ = 0;
v___x_69_ = l_Std_Time_TimeZone_instInhabitedLocalTimeType_default;
v_time_70_ = lean_array_get_borrowed(v___x_67_, v_transitionTimes_65_, v_index_63_);
v___x_71_ = lean_box(v___x_68_);
v_indice_72_ = lean_array_get(v___x_71_, v_transitionIndices_66_, v_index_63_);
lean_dec(v___x_71_);
v___x_73_ = lean_unbox(v_indice_72_);
lean_dec(v_indice_72_);
v___x_74_ = lean_uint8_to_nat(v___x_73_);
v___x_75_ = lean_array_get_borrowed(v___x_69_, v_times_62_, v___x_74_);
lean_inc(v___x_75_);
lean_inc(v_time_70_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v_time_70_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTransition___boxed(lean_object* v_times_78_, lean_object* v_index_79_, lean_object* v_tz_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Std_Time_TimeZone_convertTransition(v_times_78_, v_index_79_, v_tz_80_);
lean_dec_ref(v_tz_80_);
lean_dec(v_index_79_);
lean_dec_ref(v_times_78_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg(lean_object* v_upperBound_84_, lean_object* v_a_85_, lean_object* v_tz_86_, lean_object* v_a_87_, lean_object* v_b_88_){
_start:
{
uint8_t v___x_89_; 
v___x_89_ = lean_nat_dec_lt(v_a_87_, v_upperBound_84_);
if (v___x_89_ == 0)
{
uint8_t v_tag_90_; 
lean_dec(v_a_87_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v_b_88_, v_tag_90_};
return _res;
}
else
{
lean_object* v___x_91_; 
v___x_91_ = l_Std_Time_TimeZone_convertTransition(v_a_85_, v_a_87_, v_tz_86_);
if (!lean_is_scalar(v___x_91_))
{
lean_object* v_val_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v_val_98_ = lean_ctor_get(v___x_91_, 0);
lean_inc(v_val_98_);
lean_dec_ref_known(v___x_91_, 1);
v___x_99_ = lean_array_push(v_b_88_, v_val_98_);
v___x_100_ = lean_unsigned_to_nat(1u);
v___x_101_ = lean_nat_add(v_a_87_, v___x_100_);
lean_dec(v_a_87_);
v_a_87_ = v___x_101_;
v_b_88_ = v___x_99_;
goto _start;
}
else
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; uint8_t v_tag_97_; 
lean_dec_ref(v_b_88_);
v___x_92_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__0));
v___x_93_ = l_Nat_reprFast(v_a_87_);
lean_dec(v_a_87_);
v___x_94_ = lean_string_append(v___x_92_, v___x_93_);
lean_dec_ref(v___x_93_);
v___x_95_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__1));
v___x_96_ = lean_string_append(v___x_94_, v___x_95_);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___boxed(lean_object* v_upperBound_104_, lean_object* v_a_105_, lean_object* v_tz_106_, lean_object* v_a_107_, lean_object* v_b_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg(v_upperBound_104_, v_a_105_, v_tz_106_, v_a_107_, v_b_108_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec_ref(v_tz_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_upperBound_104_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg(lean_object* v_upperBound_111_, lean_object* v_tz_112_, lean_object* v_id_113_, lean_object* v_a_114_, lean_object* v_b_115_){
_start:
{
uint8_t v___x_116_; 
v___x_116_ = lean_nat_dec_lt(v_a_114_, v_upperBound_111_);
if (v___x_116_ == 0)
{
uint8_t v_tag_117_; 
lean_dec(v_a_114_);
lean_dec_ref(v_id_113_);
v_tag_117_ = 1;
struct lean_results_1 _res = {v_b_115_, v_tag_117_};
return _res;
}
else
{
lean_object* v___x_118_; 
lean_inc_ref(v_id_113_);
v___x_118_ = l_Std_Time_TimeZone_convertLocalTimeType(v_a_114_, v_tz_112_, v_id_113_);
if (!lean_is_scalar(v___x_118_))
{
lean_object* v_val_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v_val_125_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_val_125_);
lean_dec_ref_known(v___x_118_, 1);
v___x_126_ = lean_array_push(v_b_115_, v_val_125_);
v___x_127_ = lean_unsigned_to_nat(1u);
v___x_128_ = lean_nat_add(v_a_114_, v___x_127_);
lean_dec(v_a_114_);
v_a_114_ = v___x_128_;
v_b_115_ = v___x_126_;
goto _start;
}
else
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
lean_dec_ref(v_b_115_);
lean_dec_ref(v_id_113_);
v___x_119_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg___closed__0));
v___x_120_ = l_Nat_reprFast(v_a_114_);
lean_dec(v_a_114_);
v___x_121_ = lean_string_append(v___x_119_, v___x_120_);
lean_dec_ref(v___x_120_);
v___x_122_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg___closed__1));
v___x_123_ = lean_string_append(v___x_121_, v___x_122_);
v_tag_124_ = 0;
struct lean_results_1 _res = {v___x_123_, v_tag_124_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg___boxed(lean_object* v_upperBound_131_, lean_object* v_tz_132_, lean_object* v_id_133_, lean_object* v_a_134_, lean_object* v_b_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg(v_upperBound_131_, v_tz_132_, v_id_133_, v_a_134_, v_b_135_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec_ref(v_tz_132_);
lean_dec(v_upperBound_131_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_convertTZifV1(lean_object* v_tz_140_, lean_object* v_id_141_){
_start:
{
lean_object* v_header_142_; lean_object* v_transitionTimes_143_; uint32_t v_typecnt_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v_times_147_; lean_object* v___y_148_; uint8_t v___y_149_; 
v_header_142_ = lean_ctor_get(v_tz_140_, 0);
v_transitionTimes_143_ = lean_ctor_get(v_tz_140_, 1);
v_typecnt_144_ = lean_ctor_get_uint32(v_header_142_, 16);
v___x_145_ = lean_uint32_to_nat(v_typecnt_144_);
v___x_146_ = lean_unsigned_to_nat(0u);
v_times_147_ = ((lean_object*)(l_Std_Time_TimeZone_convertTZifV1___closed__0));
lean_inc_ref(v_id_141_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg(v___x_145_, v_tz_140_, v_id_141_, v___x_146_, v_times_147_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
lean_dec(v___x_145_);
if (v___y_149_ == 0)
{
uint8_t v_tag_150_; 
lean_dec_ref(v_id_141_);
v_tag_150_ = 0;
struct lean_results_1 _res = {v___y_148_, v_tag_150_};
return _res;
}
else
{
lean_object* v___x_151_; lean_object* v___y_152_; uint8_t v___y_153_; 
v___x_151_ = lean_array_get_size(v_transitionTimes_143_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg(v___x_151_, v___y_148_, v_tz_140_, v___x_146_, v_times_147_);
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
lean_dec(v___y_148_);
if (v___y_153_ == 0)
{
uint8_t v_tag_154_; 
lean_dec_ref(v_id_141_);
v_tag_154_ = 0;
struct lean_results_1 _res = {v___y_152_, v_tag_154_};
return _res;
}
else
{
lean_object* v___x_155_; 
lean_inc_ref(v_id_141_);
v___x_155_ = l_Std_Time_TimeZone_convertLocalTimeType(v___x_146_, v_tz_140_, v_id_141_);
if (!lean_is_scalar(v___x_155_))
{
lean_object* v_val_159_; lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v_tag_162_; 
lean_dec_ref(v_id_141_);
v_val_159_ = lean_ctor_get(v___x_155_, 0);
lean_inc(v_val_159_);
lean_dec_ref_known(v___x_155_, 1);
v___x_160_ = lean_box(0);
v___x_161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_161_, 0, v_val_159_);
lean_ctor_set(v___x_161_, 1, v___y_152_);
lean_ctor_set(v___x_161_, 2, v___x_160_);
v_tag_162_ = 1;
struct lean_results_1 _res = {v___x_161_, v_tag_162_};
return _res;
}
else
{
lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v_tag_158_; 
lean_dec(v___y_152_);
v___x_156_ = ((lean_object*)(l_Std_Time_TimeZone_convertTZifV1___closed__1));
v___x_157_ = lean_string_append(v___x_156_, v_id_141_);
lean_dec_ref(v_id_141_);
v_tag_158_ = 0;
struct lean_results_1 _res = {v___x_157_, v_tag_158_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTZifV1___boxed(lean_object* v_tz_163_, lean_object* v_id_164_){
_start:
{
lean_object* v_res_165_; 
{
struct lean_results_1 _res = l_Std_Time_TimeZone_convertTZifV1(v_tz_163_, v_id_164_);
v_res_165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_165_, 0, _res.v0);
}
lean_dec_ref(v_tz_163_);
return v_res_165_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0(lean_object* v_upperBound_166_, lean_object* v_a_167_, lean_object* v_tz_168_, lean_object* v_inst_169_, lean_object* v_R_170_, lean_object* v_a_171_, lean_object* v_b_172_, lean_object* v_c_173_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___redArg(v_upperBound_166_, v_a_167_, v_tz_168_, v_a_171_, v_b_172_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0___boxed(lean_object* v_upperBound_176_, lean_object* v_a_177_, lean_object* v_tz_178_, lean_object* v_inst_179_, lean_object* v_R_180_, lean_object* v_a_181_, lean_object* v_b_182_, lean_object* v_c_183_){
_start:
{
lean_object* v_res_184_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__0(v_upperBound_176_, v_a_177_, v_tz_178_, v_inst_179_, v_R_180_, v_a_181_, v_b_182_, v_c_183_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec_ref(v_tz_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_upperBound_176_);
return v_res_184_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1(lean_object* v_upperBound_185_, lean_object* v_tz_186_, lean_object* v_id_187_, lean_object* v_inst_188_, lean_object* v_R_189_, lean_object* v_a_190_, lean_object* v_b_191_, lean_object* v_c_192_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___redArg(v_upperBound_185_, v_tz_186_, v_id_187_, v_a_190_, v_b_191_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1___boxed(lean_object* v_upperBound_195_, lean_object* v_tz_196_, lean_object* v_id_197_, lean_object* v_inst_198_, lean_object* v_R_199_, lean_object* v_a_200_, lean_object* v_b_201_, lean_object* v_c_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Std_Time_TimeZone_convertTZifV1_spec__1(v_upperBound_195_, v_tz_196_, v_id_197_, v_inst_198_, v_R_199_, v_a_200_, v_b_201_, v_c_202_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec_ref(v_tz_196_);
lean_dec(v_upperBound_195_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_convertTZifV2(lean_object* v_tz_206_, lean_object* v_id_207_){
_start:
{
lean_object* v_toTZifV1_208_; lean_object* v_footer_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v_toTZifV1_208_ = lean_ctor_get(v_tz_206_, 0);
lean_inc_ref(v_toTZifV1_208_);
v_footer_209_ = lean_ctor_get(v_tz_206_, 1);
lean_inc(v_footer_209_);
lean_dec_ref(v_tz_206_);
{
struct lean_results_1 _res = l_Std_Time_TimeZone_convertTZifV1(v_toTZifV1_208_, v_id_207_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
lean_dec(v_footer_209_);
lean_dec_ref(v_toTZifV1_208_);
struct lean_results_1 _res = {v___y_210_, v___y_211_};
return _res;
}
else
{
if (!lean_is_scalar(v_footer_209_))
{
lean_object* v_header_212_; lean_object* v_val_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_241_; 
v_header_212_ = lean_ctor_get(v_toTZifV1_208_, 0);
lean_inc_ref(v_header_212_);
lean_dec_ref(v_toTZifV1_208_);
v_val_213_ = lean_ctor_get(v_footer_209_, 0);
v_isSharedCheck_241_ = !lean_is_exclusive(v_footer_209_);
if (v_isSharedCheck_241_ == 0)
{
v___x_215_ = v_footer_209_;
v_isShared_216_ = v_isSharedCheck_241_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_val_213_);
lean_dec(v_footer_209_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_241_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
uint8_t v_version_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v_version_217_ = lean_ctor_get_uint8(v_header_212_, 24);
lean_dec_ref(v_header_212_);
v___x_218_ = ((lean_object*)(l_Std_Time_TimeZone_convertTZifV2___closed__0));
v___x_219_ = lean_string_dec_eq(v_val_213_, v___x_218_);
if (v___x_219_ == 0)
{
uint8_t v___x_220_; uint8_t v___x_221_; lean_object* v___y_222_; uint8_t v___y_223_; 
v___x_220_ = 51;
v___x_221_ = lean_uint8_dec_eq(v_version_217_, v___x_220_);
{
struct lean_results_1 _res = l_Std_Time_TimeZone_parsePosixTz(v_val_213_, v___x_221_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
if (v___y_223_ == 0)
{
lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v_tag_226_; 
lean_del_object(v___x_215_);
lean_dec(v___y_210_);
v___x_224_ = ((lean_object*)(l_Std_Time_TimeZone_convertTZifV2___closed__1));
v___x_225_ = lean_string_append(v___x_224_, v___y_222_);
lean_dec(v___y_222_);
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
else
{
lean_object* v_initialLocalTimeType_227_; lean_object* v_transitions_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_239_; 
v_initialLocalTimeType_227_ = lean_ctor_get(v___y_210_, 0);
v_transitions_228_ = lean_ctor_get(v___y_210_, 1);
v_isSharedCheck_239_ = !lean_is_exclusive(v___y_210_);
if (v_isSharedCheck_239_ == 0)
{
lean_object* v_unused_240_; 
v_unused_240_ = lean_ctor_get(v___y_210_, 2);
lean_dec(v_unused_240_);
v___x_230_ = v___y_210_;
v_isShared_231_ = v_isSharedCheck_239_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_transitions_228_);
lean_inc(v_initialLocalTimeType_227_);
lean_dec(v___y_210_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_239_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v___x_233_; 
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 0, v___y_222_);
v___x_233_ = v___x_215_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___y_222_);
v___x_233_ = v_reuseFailAlloc_238_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_235_; 
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 2, v___x_233_);
v___x_235_ = v___x_230_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v_initialLocalTimeType_227_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_transitions_228_);
lean_ctor_set(v_reuseFailAlloc_237_, 2, v___x_233_);
v___x_235_ = v_reuseFailAlloc_237_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
uint8_t v_tag_236_; 
v_tag_236_ = 1;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_215_);
lean_dec(v_val_213_);
struct lean_results_1 _res = {v___y_210_, v___y_211_};
return _res;
}
}
}
else
{
lean_dec_ref(v_toTZifV1_208_);
struct lean_results_1 _res = {v___y_210_, v___y_211_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTZifV2___boxed(lean_object* v_tz_242_, lean_object* v_id_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l_Std_Time_TimeZone_convertTZifV2(v_tz_242_, v_id_243_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_TimeZone_convertTZif(lean_object* v_tz_245_, lean_object* v_id_246_){
_start:
{
lean_object* v_v2_247_; 
v_v2_247_ = lean_ctor_get(v_tz_245_, 1);
if (!lean_is_scalar(v_v2_247_))
{
lean_object* v_val_251_; 
lean_inc_ref(v_v2_247_);
lean_dec_ref(v_tz_245_);
v_val_251_ = lean_ctor_get(v_v2_247_, 0);
lean_inc(v_val_251_);
lean_dec_ref_known(v_v2_247_, 1);
return l_Std_Time_TimeZone_convertTZifV2(v_val_251_, v_id_246_);
}
else
{
lean_object* v_v1_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
v_v1_248_ = lean_ctor_get(v_tz_245_, 0);
lean_inc_ref(v_v1_248_);
lean_dec_ref(v_tz_245_);
{
struct lean_results_1 _res = l_Std_Time_TimeZone_convertTZifV1(v_v1_248_, v_id_246_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
lean_dec_ref(v_v1_248_);
struct lean_results_1 _res = {v___y_249_, v___y_250_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_TimeZone_convertTZif___boxed(lean_object* v_tz_254_, lean_object* v_id_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_Std_Time_TimeZone_convertTZif(v_tz_254_, v_id_255_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
return v_res_256_;
}
}
lean_object* runtime_initialize_Std_Time_Zoned_ZoneRules(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_Database_TzIf(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_Database_PosixTz(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Zoned_ZoneRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_TzIf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_PosixTz(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Zoned_ZoneRules(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_Database_TzIf(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_Database_PosixTz(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Zoned_ZoneRules(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_Database_TzIf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_Database_PosixTz(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Zoned_Database_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
