// Lean compiler output
// Module: Std.Time.Zoned.Database.Windows
// Imports: public import Init.Data.SInt.Basic public import Std.Time.Zoned.Database.Basic import Init.While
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
lean_object* lean_int64_to_int_sint(uint64_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_int64_dec_le(uint64_t, uint64_t);
uint64_t lean_int64_of_nat(lean_object*);
uint64_t lean_int64_neg(uint64_t);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* lean_windows_get_next_transition(lean_object*, uint64_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getNextTransition___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_get_windows_local_timezone_id_at(uint64_t);
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getLocalTimeZoneIdentifierAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime___boxed(lean_object*);
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___closed__0;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_Database_Windows_getZoneRules___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Std_Time_Database_Windows_getZoneRules___closed__0;
static lean_once_cell_t l_Std_Time_Database_Windows_getZoneRules___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Std_Time_Database_Windows_getZoneRules___closed__1;
static const lean_array_object l_Std_Time_Database_Windows_getZoneRules___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Time_Database_Windows_getZoneRules___closed__2 = (const lean_object*)&l_Std_Time_Database_Windows_getZoneRules___closed__2_value;
static const lean_string_object l_Std_Time_Database_Windows_getZoneRules___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "cannot find first transition in zone rules"};
static const lean_object* l_Std_Time_Database_Windows_getZoneRules___closed__3 = (const lean_object*)&l_Std_Time_Database_Windows_getZoneRules___closed__3_value;
static lean_once_cell_t l_Std_Time_Database_Windows_getZoneRules___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Database_Windows_getZoneRules___closed__4;
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1;
static lean_once_cell_t l_Std_Time_Database_Windows_getZoneRules___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Database_Windows_getZoneRules___closed__5;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_Windows_getZoneRules(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getZoneRules___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Std_Time_Database_Windows_getZoneRules_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_Database_Windows_getZoneRules_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_WindowsDb_default;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_WindowsDb_inst___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_WindowsDb_inst___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_WindowsDb_inst___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_WindowsDb_inst___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_Database_WindowsDb_inst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Database_WindowsDb_inst___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_WindowsDb_inst___closed__0 = (const lean_object*)&l_Std_Time_Database_WindowsDb_inst___closed__0_value;
static const lean_closure_object l_Std_Time_Database_WindowsDb_inst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Database_WindowsDb_inst___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Database_WindowsDb_inst___closed__1 = (const lean_object*)&l_Std_Time_Database_WindowsDb_inst___closed__1_value;
static const lean_ctor_object l_Std_Time_Database_WindowsDb_inst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Time_Database_WindowsDb_inst___closed__0_value),((lean_object*)&l_Std_Time_Database_WindowsDb_inst___closed__1_value)}};
static const lean_object* l_Std_Time_Database_WindowsDb_inst___closed__2 = (const lean_object*)&l_Std_Time_Database_WindowsDb_inst___closed__2_value;
LEAN_EXPORT const lean_object* l_Std_Time_Database_WindowsDb_inst = (const lean_object*)&l_Std_Time_Database_WindowsDb_inst___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getNextTransition___boxed(lean_object* v_a_00___x40___internal___hyg_5_, lean_object* v_a_00___x40___internal___hyg_6_, lean_object* v_a_00___x40___internal___hyg_7_, lean_object* v_a_00___x40___internal___hyg_8_){
_start:
{
uint64_t v_a_00___x40___internal___hyg_2__boxed_9_; uint8_t v_a_00___x40___internal___hyg_3__boxed_10_; lean_object* v_res_11_; 
v_a_00___x40___internal___hyg_2__boxed_9_ = lean_unbox_uint64(v_a_00___x40___internal___hyg_6_);
lean_dec_ref(v_a_00___x40___internal___hyg_6_);
v_a_00___x40___internal___hyg_3__boxed_10_ = lean_unbox(v_a_00___x40___internal___hyg_7_);
v_res_11_ = lean_windows_get_next_transition(v_a_00___x40___internal___hyg_5_, v_a_00___x40___internal___hyg_2__boxed_9_, v_a_00___x40___internal___hyg_3__boxed_10_);
lean_dec_ref(v_a_00___x40___internal___hyg_5_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getLocalTimeZoneIdentifierAt___boxed(lean_object* v_a_00___x40___internal___hyg_14_, lean_object* v_a_00___x40___internal___hyg_15_){
_start:
{
uint64_t v_a_00___x40___internal___hyg_1__boxed_16_; lean_object* v_res_17_; 
v_a_00___x40___internal___hyg_1__boxed_16_ = lean_unbox_uint64(v_a_00___x40___internal___hyg_14_);
lean_dec_ref(v_a_00___x40___internal___hyg_14_);
v_res_17_ = lean_get_windows_local_timezone_id_at(v_a_00___x40___internal___hyg_1__boxed_16_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime(lean_object* v_res_18_){
_start:
{
lean_object* v_offset_19_; lean_object* v_name_20_; lean_object* v_abbreviation_21_; uint8_t v_isDST_22_; uint8_t v___x_23_; uint8_t v___x_24_; lean_object* v___x_25_; 
v_offset_19_ = lean_ctor_get(v_res_18_, 0);
v_name_20_ = lean_ctor_get(v_res_18_, 1);
v_abbreviation_21_ = lean_ctor_get(v_res_18_, 2);
v_isDST_22_ = lean_ctor_get_uint8(v_res_18_, sizeof(void*)*3);
v___x_23_ = 0;
v___x_24_ = 1;
lean_inc_ref(v_name_20_);
lean_inc_ref(v_abbreviation_21_);
lean_inc(v_offset_19_);
v___x_25_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_25_, 0, v_offset_19_);
lean_ctor_set(v___x_25_, 1, v_abbreviation_21_);
lean_ctor_set(v___x_25_, 2, v_name_20_);
lean_ctor_set_uint8(v___x_25_, sizeof(void*)*3, v_isDST_22_);
lean_ctor_set_uint8(v___x_25_, sizeof(void*)*3 + 1, v___x_23_);
lean_ctor_set_uint8(v___x_25_, sizeof(void*)*3 + 2, v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime___boxed(lean_object* v_res_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime(v_res_26_);
lean_dec_ref(v_res_26_);
return v_res_27_;
}
}
static uint64_t _init_l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_28_; uint64_t v___x_29_; 
v___x_28_ = lean_uint64_to_nat(32503690800ULL);
v___x_29_ = lean_int64_of_nat(v___x_28_);
lean_dec(v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg(lean_object* v_id_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_fst_33_; lean_object* v_snd_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_76_; 
v_fst_33_ = lean_ctor_get(v_a_31_, 0);
v_snd_34_ = lean_ctor_get(v_a_31_, 1);
v_isSharedCheck_76_ = !lean_is_exclusive(v_a_31_);
if (v_isSharedCheck_76_ == 0)
{
v___x_36_ = v_a_31_;
v_isShared_37_ = v_isSharedCheck_76_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_snd_34_);
lean_inc(v_fst_33_);
lean_dec(v_a_31_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_76_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
uint8_t v___x_38_; uint64_t v___x_39_; lean_object* v___x_40_; 
v___x_38_ = 0;
v___x_39_ = lean_unbox_uint64(v_fst_33_);
v___x_40_ = lean_windows_get_next_transition(v_id_30_, v___x_39_, v___x_38_);
if (lean_ptr_tag(v___x_40_) == 0)
{
lean_object* v_a_41_; 
v_a_41_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_41_);
lean_dec_ref_known(v___x_40_, 1);
if (!lean_is_scalar(v_a_41_))
{
lean_object* v_val_46_; lean_object* v_fst_47_; lean_object* v_snd_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_73_; 
v_val_46_ = lean_ctor_get(v_a_41_, 0);
lean_inc(v_val_46_);
lean_dec_ref_known(v_a_41_, 1);
v_fst_47_ = lean_ctor_get(v_val_46_, 0);
v_snd_48_ = lean_ctor_get(v_val_46_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v_val_46_);
if (v_isSharedCheck_73_ == 0)
{
v___x_50_ = v_val_46_;
v_isShared_51_ = v_isSharedCheck_73_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_snd_48_);
lean_inc(v_fst_47_);
lean_dec(v_val_46_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_73_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
uint64_t v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; uint64_t v___x_62_; uint64_t v___x_63_; uint8_t v___x_64_; 
v___x_52_ = lean_unbox_uint64(v_fst_33_);
v___x_53_ = lean_int64_to_int_sint(v___x_52_);
v___x_54_ = l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime(v_snd_48_);
lean_dec(v_snd_48_);
v___x_55_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_53_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
v___x_56_ = lean_array_push(v_snd_34_, v___x_55_);
v___x_62_ = lean_unbox_uint64(v_fst_47_);
v___x_63_ = lean_unbox_uint64(v_fst_33_);
v___x_64_ = lean_int64_dec_le(v___x_62_, v___x_63_);
if (v___x_64_ == 0)
{
uint64_t v___x_65_; uint64_t v___x_66_; uint8_t v___x_67_; 
v___x_65_ = lean_uint64_once(&l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___closed__0);
v___x_66_ = lean_unbox_uint64(v_fst_47_);
v___x_67_ = lean_int64_dec_le(v___x_65_, v___x_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_69_; 
lean_del_object(v___x_50_);
lean_dec(v_fst_33_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 1, v___x_56_);
lean_ctor_set(v___x_36_, 0, v_fst_47_);
v___x_69_ = v___x_36_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_fst_47_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v___x_56_);
v___x_69_ = v_reuseFailAlloc_72_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
v_a_31_ = v___x_69_;
goto _start;
}
}
else
{
lean_dec(v_fst_47_);
lean_del_object(v___x_36_);
goto v___jp_57_;
}
}
else
{
lean_dec(v_fst_47_);
lean_del_object(v___x_36_);
goto v___jp_57_;
}
v___jp_57_:
{
lean_object* v___x_59_; 
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 1, v___x_56_);
lean_ctor_set(v___x_50_, 0, v_fst_33_);
v___x_59_ = v___x_50_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_fst_33_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v___x_56_);
v___x_59_ = v_reuseFailAlloc_61_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
uint8_t v_tag_60_; 
v_tag_60_ = 0;
struct lean_results_1 _res = {v___x_59_, v_tag_60_};
return _res;
}
}
}
}
else
{
lean_object* v___x_43_; 
if (v_isShared_37_ == 0)
{
v___x_43_ = v___x_36_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_fst_33_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v_snd_34_);
v___x_43_ = v_reuseFailAlloc_45_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
uint8_t v_tag_44_; 
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
}
}
else
{
lean_object* v_a_74_; uint8_t v_tag_75_; 
lean_del_object(v___x_36_);
lean_dec(v_snd_34_);
lean_dec(v_fst_33_);
v_a_74_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_74_);
lean_dec_ref_known(v___x_40_, 1);
v_tag_75_ = 1;
struct lean_results_1 _res = {v_a_74_, v_tag_75_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg___boxed(lean_object* v_id_77_, lean_object* v_a_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg(v_id_77_, v_a_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec_ref(v_id_77_);
return v_res_80_;
}
}
static uint64_t _init_l_Std_Time_Database_Windows_getZoneRules___closed__0(void){
_start:
{
lean_object* v___x_81_; uint64_t v___x_82_; 
v___x_81_ = lean_unsigned_to_nat(2147483648u);
v___x_82_ = lean_int64_of_nat(v___x_81_);
lean_dec(v___x_81_);
return v___x_82_;
}
}
static uint64_t _init_l_Std_Time_Database_Windows_getZoneRules___closed__1(void){
_start:
{
uint64_t v___x_83_; uint64_t v_start_84_; 
v___x_83_ = lean_uint64_once(&l_Std_Time_Database_Windows_getZoneRules___closed__0, &l_Std_Time_Database_Windows_getZoneRules___closed__0_once, _init_l_Std_Time_Database_Windows_getZoneRules___closed__0);
v_start_84_ = lean_int64_neg(v___x_83_);
return v_start_84_;
}
}
static lean_object* _init_l_Std_Time_Database_Windows_getZoneRules___closed__4(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = ((lean_object*)(l_Std_Time_Database_Windows_getZoneRules___closed__3));
v___x_89_ = lean_mk_io_user_error(v___x_88_);
return v___x_89_;
}
}
static lean_object* _init_l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1(void){
_start:
{
uint64_t v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_uint64_once(&l_Std_Time_Database_Windows_getZoneRules___closed__1, &l_Std_Time_Database_Windows_getZoneRules___closed__1_once, _init_l_Std_Time_Database_Windows_getZoneRules___closed__1);
v___x_91_ = lean_box_uint64(v___x_90_);
return v___x_91_;
}
}
static lean_object* _init_l_Std_Time_Database_Windows_getZoneRules___closed__5(void){
_start:
{
lean_object* v_transitions_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v_transitions_92_ = ((lean_object*)(l_Std_Time_Database_Windows_getZoneRules___closed__2));
v___x_93_ = l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1;
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_93_);
lean_ctor_set(v___x_94_, 1, v_transitions_92_);
return v___x_94_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_Windows_getZoneRules(lean_object* v_id_95_){
_start:
{
uint64_t v_start_97_; uint8_t v___x_98_; lean_object* v___x_99_; 
v_start_97_ = lean_uint64_once(&l_Std_Time_Database_Windows_getZoneRules___closed__1, &l_Std_Time_Database_Windows_getZoneRules___closed__1_once, _init_l_Std_Time_Database_Windows_getZoneRules___closed__1);
v___x_98_ = 1;
v___x_99_ = lean_windows_get_next_transition(v_id_95_, v_start_97_, v___x_98_);
if (lean_ptr_tag(v___x_99_) == 0)
{
lean_object* v_a_100_; 
v_a_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_a_100_);
lean_dec_ref_known(v___x_99_, 1);
if (!lean_is_scalar(v_a_100_))
{
lean_object* v_val_103_; lean_object* v_snd_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___y_107_; uint8_t v___y_108_; 
v_val_103_ = lean_ctor_get(v_a_100_, 0);
lean_inc(v_val_103_);
lean_dec_ref_known(v_a_100_, 1);
v_snd_104_ = lean_ctor_get(v_val_103_, 1);
lean_inc(v_snd_104_);
lean_dec(v_val_103_);
v___x_105_ = l___private_Std_Time_Zoned_Database_Windows_0__Std_Time_Database_Windows_getZoneRules_toLocalTime(v_snd_104_);
lean_dec(v_snd_104_);
v___x_106_ = lean_obj_once(&l_Std_Time_Database_Windows_getZoneRules___closed__5, &l_Std_Time_Database_Windows_getZoneRules___closed__5_once, _init_l_Std_Time_Database_Windows_getZoneRules___closed__5);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg(v_id_95_, v___x_106_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
lean_object* v_snd_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v_tag_112_; 
v_snd_109_ = lean_ctor_get(v___y_107_, 1);
lean_inc(v_snd_109_);
lean_dec(v___y_107_);
v___x_110_ = lean_box(0);
v___x_111_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_111_, 0, v___x_105_);
lean_ctor_set(v___x_111_, 1, v_snd_109_);
lean_ctor_set(v___x_111_, 2, v___x_110_);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
else
{
uint8_t v_tag_113_; 
lean_dec_ref(v___x_105_);
v_tag_113_ = 1;
struct lean_results_1 _res = {v___y_107_, v_tag_113_};
return _res;
}
}
else
{
lean_object* v___x_101_; uint8_t v_tag_102_; 
v___x_101_ = lean_obj_once(&l_Std_Time_Database_Windows_getZoneRules___closed__4, &l_Std_Time_Database_Windows_getZoneRules___closed__4_once, _init_l_Std_Time_Database_Windows_getZoneRules___closed__4);
v_tag_102_ = 1;
struct lean_results_1 _res = {v___x_101_, v_tag_102_};
return _res;
}
}
else
{
lean_object* v_a_114_; uint8_t v_tag_115_; 
v_a_114_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_a_114_);
lean_dec_ref_known(v___x_99_, 1);
v_tag_115_ = 1;
struct lean_results_1 _res = {v_a_114_, v_tag_115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_Windows_getZoneRules___boxed(lean_object* v_id_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Std_Time_Database_Windows_getZoneRules(v_id_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec_ref(v_id_116_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Std_Time_Database_Windows_getZoneRules_spec__0_spec__0(lean_object* v_a_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = lean_nat_to_int(v_a_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Time_Database_Windows_getZoneRules_spec__0(lean_object* v_a_121_){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_nat_to_int(v_a_121_);
v___x_123_ = l_Rat_ofInt(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1(lean_object* v_id_124_, lean_object* v_inst_125_, lean_object* v_a_126_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___redArg(v_id_124_, v_a_126_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1___boxed(lean_object* v_id_130_, lean_object* v_inst_131_, lean_object* v_a_132_, lean_object* v___y_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Std_Time_Database_Windows_getZoneRules_spec__1(v_id_130_, v_inst_131_, v_a_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec_ref(v_id_130_);
return v_res_134_;
}
}
static lean_object* _init_l_Std_Time_Database_WindowsDb_default(void){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_box(0);
return v___x_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_WindowsDb_inst___lam__0(lean_object* v_x_136_, lean_object* v_id_137_){
_start:
{
return l_Std_Time_Database_Windows_getZoneRules(v_id_137_);
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_WindowsDb_inst___lam__0___boxed(lean_object* v_x_141_, lean_object* v_id_142_, lean_object* v___y_143_){
_start:
{
lean_object* v_res_144_; 
{
struct lean_results_1 _res = l_Std_Time_Database_WindowsDb_inst___lam__0(v_x_141_, v_id_142_);
v_res_144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_144_, 0, _res.v0);
}
lean_dec_ref(v_id_142_);
return v_res_144_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_WindowsDb_inst___lam__1(lean_object* v_x_145_){
_start:
{
uint64_t v___x_147_; lean_object* v___x_148_; 
v___x_147_ = lean_uint64_once(&l_Std_Time_Database_Windows_getZoneRules___closed__1, &l_Std_Time_Database_Windows_getZoneRules___closed__1_once, _init_l_Std_Time_Database_Windows_getZoneRules___closed__1);
v___x_148_ = lean_get_windows_local_timezone_id_at(v___x_147_);
if (lean_ptr_tag(v___x_148_) == 0)
{
lean_object* v_a_149_; lean_object* v___y_150_; uint8_t v___y_151_; 
v_a_149_ = lean_ctor_get(v___x_148_, 0);
lean_inc(v_a_149_);
lean_dec_ref_known(v___x_148_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_Windows_getZoneRules(v_a_149_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
lean_dec(v_a_149_);
struct lean_results_1 _res = {v___y_150_, v___y_151_};
return _res;
}
else
{
lean_object* v_a_152_; uint8_t v_tag_153_; 
v_a_152_ = lean_ctor_get(v___x_148_, 0);
lean_inc(v_a_152_);
lean_dec_ref_known(v___x_148_, 1);
v_tag_153_ = 1;
struct lean_results_1 _res = {v_a_152_, v_tag_153_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_WindowsDb_inst___lam__1___boxed(lean_object* v_x_154_, lean_object* v___y_155_){
_start:
{
lean_object* v_res_156_; 
{
struct lean_results_1 _res = l_Std_Time_Database_WindowsDb_inst___lam__1(v_x_154_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
return v_res_156_;
}
}
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Zoned_Database_Windows(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1 = _init_l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1();
lean_mark_persistent(l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1);
l_Std_Time_Database_WindowsDb_default = _init_l_Std_Time_Database_WindowsDb_default();
lean_mark_persistent(l_Std_Time_Database_WindowsDb_default);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Zoned_Database_Windows(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Zoned_Database_Windows(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_Windows(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Zoned_Database_Windows(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Zoned_Database_Windows(builtin);
}
#ifdef __cplusplus
}
#endif
