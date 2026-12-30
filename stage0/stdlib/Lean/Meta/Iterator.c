// Lean compiler output
// Module: Lean.Meta.Iterator
// Imports: public import Lean.Meta.Basic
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_ofList___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_ofList___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_ofList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_ofList___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_ofList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_ofList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_filterMapM___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_filterMapM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Iterator_head___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Meta_Iterator_head___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Iterator_head___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Iterator_head___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Iterator_head___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_head___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_head___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_head(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_head___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_firstM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_firstM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_firstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_firstM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_ofList___redArg___lam__0(lean_object* v_a_1_, lean_object* v_val_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v_a_1_, v___y_4_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
lean_object* v___x_10_; 
lean_dec(v___y_8_);
v___x_10_ = lean_st_ref_get(v_val_2_);
if (!lean_is_scalar(v___x_10_))
{
lean_object* v_head_13_; lean_object* v_tail_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_27_; 
v_head_13_ = lean_ctor_get(v___x_10_, 0);
v_tail_14_ = lean_ctor_get(v___x_10_, 1);
v_isSharedCheck_27_ = !lean_is_exclusive(v___x_10_);
if (v_isSharedCheck_27_ == 0)
{
v___x_16_ = v___x_10_;
v_isShared_17_ = v_isSharedCheck_27_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_tail_14_);
lean_inc(v_head_13_);
lean_dec(v___x_10_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_27_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v___x_18_; lean_object* v___y_19_; uint8_t v___y_20_; 
v___x_18_ = lean_st_ref_swap(v_val_2_, v_tail_14_);
lean_dec(v___x_18_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_4_, v___y_6_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
lean_object* v___x_22_; 
if (v_isShared_17_ == 0)
{
lean_ctor_set_tag(v___x_16_, 0);
lean_ctor_set(v___x_16_, 1, v___y_19_);
v___x_22_ = v___x_16_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_head_13_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v___y_19_);
v___x_22_ = v_reuseFailAlloc_25_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
lean_object* v___x_23_; uint8_t v_tag_24_; 
v___x_23_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
}
else
{
uint8_t v_tag_26_; 
lean_del_object(v___x_16_);
lean_dec(v_head_13_);
v_tag_26_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_26_};
return _res;
}
}
}
else
{
lean_object* v___x_11_; uint8_t v_tag_12_; 
v___x_11_ = lean_box(0);
v_tag_12_ = 0;
struct lean_results_1 _res = {v___x_11_, v_tag_12_};
return _res;
}
}
else
{
uint8_t v_tag_28_; 
v_tag_28_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_28_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_ofList___redArg___lam__0___boxed(lean_object* v_a_29_, lean_object* v_val_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v_res_36_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_ofList___redArg___lam__0(v_a_29_, v_val_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_);
v_res_36_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_36_, 0, _res.v0);
}
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
lean_dec(v_val_30_);
return v_res_36_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_ofList___redArg(lean_object* v_l_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v___y_41_; uint8_t v___y_42_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_38_, v_a_39_);
v___y_41_ = _res.v0;
v___y_42_ = _res.v1;
}
if (v___y_42_ == 0)
{
lean_object* v___x_43_; lean_object* v___f_44_; uint8_t v_tag_45_; 
v___x_43_ = lean_st_mk_ref(v_l_37_);
v___f_44_ = lean_alloc_closure((void*)(l_Lean_Meta_Iterator_ofList___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_44_, 0, v___y_41_);
lean_closure_set(v___f_44_, 1, v___x_43_);
v_tag_45_ = 0;
struct lean_results_1 _res = {v___f_44_, v_tag_45_};
return _res;
}
else
{
uint8_t v_tag_46_; 
lean_dec(v_l_37_);
v_tag_46_ = 1;
struct lean_results_1 _res = {v___y_41_, v_tag_46_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_ofList___redArg___boxed(lean_object* v_l_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_ofList___redArg(v_l_47_, v_a_48_, v_a_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v_a_49_);
lean_dec(v_a_48_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_ofList(lean_object* v_00_u03b1_52_, lean_object* v_l_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
return l_Lean_Meta_Iterator_ofList___redArg(v_l_53_, v_a_55_, v_a_57_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_ofList___boxed(lean_object* v_00_u03b1_61_, lean_object* v_l_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_ofList(v_00_u03b1_61_, v_l_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___redArg(lean_object* v_f_69_, lean_object* v_L_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v___x_76_; 
lean_inc_ref(v_L_70_);
lean_inc(v_a_74_);
lean_inc_ref(v_a_73_);
lean_inc(v_a_72_);
lean_inc_ref(v_a_71_);
v___x_76_ = lean_apply_5(v_L_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, lean_box(0));
if (lean_ptr_tag(v___x_76_) == 0)
{
lean_object* v_a_77_; 
v_a_77_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_77_);
lean_dec_ref_known(v___x_76_, 1);
if (!lean_is_scalar(v_a_77_))
{
lean_object* v_val_80_; lean_object* v_fst_81_; lean_object* v_snd_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_110_; 
v_val_80_ = lean_ctor_get(v_a_77_, 0);
lean_inc(v_val_80_);
lean_dec_ref_known(v_a_77_, 1);
v_fst_81_ = lean_ctor_get(v_val_80_, 0);
v_snd_82_ = lean_ctor_get(v_val_80_, 1);
v_isSharedCheck_110_ = !lean_is_exclusive(v_val_80_);
if (v_isSharedCheck_110_ == 0)
{
v___x_84_ = v_val_80_;
v_isShared_85_ = v_isSharedCheck_110_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_snd_82_);
lean_inc(v_fst_81_);
lean_dec(v_val_80_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_110_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
lean_object* v___y_86_; uint8_t v___y_87_; 
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v_snd_82_, v_a_72_, v_a_74_);
v___y_86_ = _res.v0;
v___y_87_ = _res.v1;
}
if (v___y_87_ == 0)
{
lean_object* v___x_88_; 
lean_dec(v___y_86_);
lean_inc_ref(v_f_69_);
lean_inc(v_a_74_);
lean_inc_ref(v_a_73_);
lean_inc(v_a_72_);
lean_inc_ref(v_a_71_);
v___x_88_ = lean_apply_6(v_f_69_, v_fst_81_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, lean_box(0));
if (lean_ptr_tag(v___x_88_) == 0)
{
lean_object* v_a_89_; 
v_a_89_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_89_);
lean_dec_ref_known(v___x_88_, 1);
if (!lean_is_scalar(v_a_89_))
{
lean_object* v_val_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_106_; 
lean_dec_ref(v_L_70_);
lean_dec_ref(v_f_69_);
v_val_92_ = lean_ctor_get(v_a_89_, 0);
v_isSharedCheck_106_ = !lean_is_exclusive(v_a_89_);
if (v_isSharedCheck_106_ == 0)
{
v___x_94_ = v_a_89_;
v_isShared_95_ = v_isSharedCheck_106_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_val_92_);
lean_dec(v_a_89_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_106_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___y_96_; uint8_t v___y_97_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_72_, v_a_74_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
lean_object* v___x_99_; 
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 1, v___y_96_);
lean_ctor_set(v___x_84_, 0, v_val_92_);
v___x_99_ = v___x_84_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_104_; 
v_reuseFailAlloc_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_104_, 0, v_val_92_);
lean_ctor_set(v_reuseFailAlloc_104_, 1, v___y_96_);
v___x_99_ = v_reuseFailAlloc_104_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v___x_101_; 
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 0, v___x_99_);
v___x_101_ = v___x_94_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_99_);
v___x_101_ = v_reuseFailAlloc_103_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
uint8_t v_tag_102_; 
v_tag_102_ = 0;
struct lean_results_1 _res = {v___x_101_, v_tag_102_};
return _res;
}
}
}
else
{
uint8_t v_tag_105_; 
lean_del_object(v___x_94_);
lean_dec(v_val_92_);
lean_del_object(v___x_84_);
v_tag_105_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_105_};
return _res;
}
}
}
else
{
lean_del_object(v___x_84_);
goto _start;
}
}
else
{
lean_object* v_a_107_; uint8_t v_tag_108_; 
lean_del_object(v___x_84_);
lean_dec_ref(v_L_70_);
lean_dec_ref(v_f_69_);
v_a_107_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_107_);
lean_dec_ref_known(v___x_88_, 1);
v_tag_108_ = 1;
struct lean_results_1 _res = {v_a_107_, v_tag_108_};
return _res;
}
}
else
{
uint8_t v_tag_109_; 
lean_del_object(v___x_84_);
lean_dec(v_fst_81_);
lean_dec_ref(v_L_70_);
lean_dec_ref(v_f_69_);
v_tag_109_ = 1;
struct lean_results_1 _res = {v___y_86_, v_tag_109_};
return _res;
}
}
}
else
{
lean_object* v___x_78_; uint8_t v_tag_79_; 
lean_dec_ref(v_L_70_);
lean_dec_ref(v_f_69_);
v___x_78_ = lean_box(0);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
else
{
lean_object* v_a_111_; uint8_t v_tag_112_; 
lean_dec_ref(v_L_70_);
lean_dec_ref(v_f_69_);
v_a_111_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_111_);
lean_dec_ref_known(v___x_76_, 1);
v_tag_112_ = 1;
struct lean_results_1 _res = {v_a_111_, v_tag_112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___redArg___boxed(lean_object* v_f_113_, lean_object* v_L_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___redArg(v_f_113_, v_L_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next(lean_object* v_00_u03b1_121_, lean_object* v_00_u03b2_122_, lean_object* v_f_123_, lean_object* v_L_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
return l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___redArg(v_f_123_, v_L_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed(lean_object* v_00_u03b1_132_, lean_object* v_00_u03b2_133_, lean_object* v_f_134_, lean_object* v_L_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next(v_00_u03b1_132_, v_00_u03b2_133_, v_f_134_, v_L_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec_ref(v_a_136_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_filterMapM___redArg(lean_object* v_f_142_, lean_object* v_L_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed), 9, 4);
lean_closure_set(v___x_144_, 0, lean_box(0));
lean_closure_set(v___x_144_, 1, lean_box(0));
lean_closure_set(v___x_144_, 2, v_f_142_);
lean_closure_set(v___x_144_, 3, v_L_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_filterMapM(lean_object* v_00_u03b1_145_, lean_object* v_00_u03b2_146_, lean_object* v_f_147_, lean_object* v_L_148_){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed), 9, 4);
lean_closure_set(v___x_149_, 0, lean_box(0));
lean_closure_set(v___x_149_, 1, lean_box(0));
lean_closure_set(v___x_149_, 2, v_f_147_);
lean_closure_set(v___x_149_, 3, v_L_148_);
return v___x_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0_spec__0(lean_object* v_msgData_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v___x_156_; lean_object* v_env_157_; uint8_t v___x_158_; lean_object* v_env_159_; lean_object* v___x_160_; lean_object* v_toCold_161_; lean_object* v_mctx_162_; lean_object* v_lctx_163_; lean_object* v_options_164_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v_tag_167_; 
v___x_156_ = lean_st_ref_get(v___y_154_);
v_env_157_ = lean_ctor_get(v___x_156_, 0);
lean_inc_ref(v_env_157_);
lean_dec(v___x_156_);
v___x_158_ = 0;
v_env_159_ = l_Lean_Environment_setRecordingDeps(v_env_157_, v___x_158_);
v___x_160_ = lean_st_ref_get(v___y_152_);
v_toCold_161_ = lean_ctor_get(v___y_153_, 0);
v_mctx_162_ = lean_ctor_get(v___x_160_, 0);
lean_inc_ref(v_mctx_162_);
lean_dec(v___x_160_);
v_lctx_163_ = lean_ctor_get(v___y_151_, 2);
v_options_164_ = lean_ctor_get(v_toCold_161_, 2);
lean_inc_ref(v_options_164_);
lean_inc_ref(v_lctx_163_);
v___x_165_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_165_, 0, v_env_159_);
lean_ctor_set(v___x_165_, 1, v_mctx_162_);
lean_ctor_set(v___x_165_, 2, v_lctx_163_);
lean_ctor_set(v___x_165_, 3, v_options_164_);
v___x_166_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
lean_ctor_set(v___x_166_, 1, v_msgData_150_);
v_tag_167_ = 0;
struct lean_results_1 _res = {v___x_166_, v_tag_167_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0_spec__0___boxed(lean_object* v_msgData_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0_spec__0(v_msgData_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg(lean_object* v_msg_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_ref_181_; lean_object* v___y_182_; uint8_t v___y_183_; lean_object* v___x_184_; uint8_t v_tag_185_; 
v_ref_181_ = lean_ctor_get(v___y_178_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0_spec__0(v_msg_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_);
v___y_182_ = _res.v0;
v___y_183_ = _res.v1;
}
lean_inc(v_ref_181_);
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v_ref_181_);
lean_ctor_set(v___x_184_, 1, v___y_182_);
v_tag_185_ = 1;
struct lean_results_1 _res = {v___x_184_, v_tag_185_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg___boxed(lean_object* v_msg_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v_res_192_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg(v_msg_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_);
v_res_192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_192_, 0, _res.v0);
}
lean_dec(v___y_190_);
lean_dec_ref(v___y_189_);
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
return v_res_192_;
}
}
static lean_object* _init_l_Lean_Meta_Iterator_head___redArg___closed__1(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_194_ = ((lean_object*)(l_Lean_Meta_Iterator_head___redArg___closed__0));
v___x_195_ = l_Lean_stringToMessageData(v___x_194_);
return v___x_195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_head___redArg(lean_object* v_L_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___x_202_; 
lean_inc(v_a_200_);
lean_inc_ref(v_a_199_);
lean_inc(v_a_198_);
lean_inc_ref(v_a_197_);
v___x_202_ = lean_apply_5(v_L_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, lean_box(0));
if (lean_ptr_tag(v___x_202_) == 0)
{
lean_object* v_a_203_; 
v_a_203_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_202_, 1);
if (!lean_is_scalar(v_a_203_))
{
lean_object* v_val_207_; lean_object* v_fst_208_; lean_object* v_snd_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v_val_207_ = lean_ctor_get(v_a_203_, 0);
lean_inc(v_val_207_);
lean_dec_ref_known(v_a_203_, 1);
v_fst_208_ = lean_ctor_get(v_val_207_, 0);
lean_inc(v_fst_208_);
v_snd_209_ = lean_ctor_get(v_val_207_, 1);
lean_inc(v_snd_209_);
lean_dec(v_val_207_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v_snd_209_, v_a_198_, v_a_200_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
uint8_t v_tag_212_; 
lean_dec(v___y_210_);
v_tag_212_ = 0;
struct lean_results_1 _res = {v_fst_208_, v_tag_212_};
return _res;
}
else
{
uint8_t v_tag_213_; 
lean_dec(v_fst_208_);
v_tag_213_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_213_};
return _res;
}
}
else
{
lean_object* v___x_204_; 
v___x_204_ = lean_obj_once(&l_Lean_Meta_Iterator_head___redArg___closed__1, &l_Lean_Meta_Iterator_head___redArg___closed__1_once, _init_l_Lean_Meta_Iterator_head___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg(v___x_204_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
}
else
{
lean_object* v_a_214_; uint8_t v_tag_215_; 
v_a_214_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_a_214_);
lean_dec_ref_known(v___x_202_, 1);
v_tag_215_ = 1;
struct lean_results_1 _res = {v_a_214_, v_tag_215_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_head___redArg___boxed(lean_object* v_L_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_head___redArg(v_L_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_head(lean_object* v_00_u03b1_223_, lean_object* v_L_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
return l_Lean_Meta_Iterator_head___redArg(v_L_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_head___boxed(lean_object* v_00_u03b1_232_, lean_object* v_L_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_head(v_00_u03b1_232_, v_L_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0(lean_object* v_00_u03b1_240_, lean_object* v_msg_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___redArg(v_msg_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0___boxed(lean_object* v_00_u03b1_249_, lean_object* v_msg_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Iterator_head_spec__0(v_00_u03b1_249_, v_msg_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_firstM___redArg(lean_object* v_L_257_, lean_object* v_f_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed), 9, 4);
lean_closure_set(v___x_264_, 0, lean_box(0));
lean_closure_set(v___x_264_, 1, lean_box(0));
lean_closure_set(v___x_264_, 2, v_f_258_);
lean_closure_set(v___x_264_, 3, v_L_257_);
return l_Lean_Meta_Iterator_head___redArg(v___x_264_, v_a_259_, v_a_260_, v_a_261_, v_a_262_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_firstM___redArg___boxed(lean_object* v_L_267_, lean_object* v_f_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_firstM___redArg(v_L_267_, v_f_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_);
v_res_274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_274_, 0, _res.v0);
}
lean_dec(v_a_272_);
lean_dec_ref(v_a_271_);
lean_dec(v_a_270_);
lean_dec_ref(v_a_269_);
return v_res_274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Iterator_firstM(lean_object* v_00_u03b1_275_, lean_object* v_00_u03b2_276_, lean_object* v_L_277_, lean_object* v_f_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_){
_start:
{
return l_Lean_Meta_Iterator_firstM___redArg(v_L_277_, v_f_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Iterator_firstM___boxed(lean_object* v_00_u03b1_286_, lean_object* v_00_u03b2_287_, lean_object* v_L_288_, lean_object* v_f_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_firstM(v_00_u03b1_286_, v_00_u03b2_287_, v_L_288_, v_f_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
return v_res_295_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Iterator(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Iterator(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Iterator(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Iterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Iterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Iterator(builtin);
}
#ifdef __cplusplus
}
#endif
