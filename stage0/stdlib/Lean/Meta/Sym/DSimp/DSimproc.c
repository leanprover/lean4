// Lean compiler output
// Module: Lean.Meta.Sym.DSimp.DSimproc
// Imports: public import Lean.Meta.Sym.DSimp.Result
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
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimproc_andThen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_DSimproc_andThen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_DSimp_instAndThenDSimproc = (const lean_object*)&l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimproc_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_DSimproc_orElse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_DSimp_instOrElseDSimproc = (const lean_object*)&l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimproc_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_DSimproc_tryCatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimproc_andThen(lean_object* v_f_1_, lean_object* v_g_2_, lean_object* v_e_u2081_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_e_u2081_3_);
v___x_14_ = lean_apply_11(v_f_1_, v_e_u2081_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
if (lean_ptr_tag(v___x_14_) == 0)
{
lean_object* v_a_15_; 
v_a_15_ = lean_ctor_get(v___x_14_, 0);
lean_inc(v_a_15_);
if (lean_obj_tag(v_a_15_) == 0)
{
uint8_t v_done_16_; 
v_done_16_ = lean_ctor_get_uint8(v_a_15_, 0);
lean_dec_ref_known(v_a_15_, 0);
if (v_done_16_ == 0)
{
lean_object* v___x_17_; 
lean_dec_ref_known(v___x_14_, 1);
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
v___x_17_ = lean_apply_11(v_g_2_, v_e_u2081_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_17_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_17_);
lean_dec_ref(v___x_17_);
return _res;
}
else
{
lean_dec_ref(v_e_u2081_3_);
lean_dec_ref(v_g_2_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
else
{
uint8_t v_done_18_; 
lean_dec_ref(v_e_u2081_3_);
v_done_18_ = lean_ctor_get_uint8(v_a_15_, sizeof(void*)*1);
if (v_done_18_ == 0)
{
lean_object* v_e_x27_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_30_; 
lean_dec_ref_known(v___x_14_, 1);
v_e_x27_19_ = lean_ctor_get(v_a_15_, 0);
v_isSharedCheck_30_ = !lean_is_exclusive(v_a_15_);
if (v_isSharedCheck_30_ == 0)
{
v___x_21_ = v_a_15_;
v_isShared_22_ = v_isSharedCheck_30_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_e_x27_19_);
lean_dec(v_a_15_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_30_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_23_; 
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_e_x27_19_);
v___x_23_ = lean_apply_11(v_g_2_, v_e_x27_19_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
if (lean_ptr_tag(v___x_23_) == 0)
{
lean_object* v_a_24_; 
v_a_24_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_a_24_);
if (lean_obj_tag(v_a_24_) == 0)
{
uint8_t v_done_25_; lean_object* v___x_27_; 
lean_dec_ref_known(v___x_23_, 1);
v_done_25_ = lean_ctor_get_uint8(v_a_24_, 0);
lean_dec_ref_known(v_a_24_, 0);
if (v_isShared_22_ == 0)
{
v___x_27_ = v___x_21_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v_e_x27_19_);
v___x_27_ = v_reuseFailAlloc_29_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
uint8_t v_tag_28_; 
lean_ctor_set_uint8(v___x_27_, sizeof(void*)*1, v_done_25_);
v_tag_28_ = 0;
struct lean_results_1 _res = {v___x_27_, v_tag_28_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_24_, 1);
lean_del_object(v___x_21_);
lean_dec_ref(v_e_x27_19_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_23_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_23_);
lean_dec_ref(v___x_23_);
return _res;
}
}
else
{
lean_del_object(v___x_21_);
lean_dec_ref(v_e_x27_19_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_23_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_23_);
lean_dec_ref(v___x_23_);
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_15_, 1);
lean_dec_ref(v_g_2_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
}
else
{
lean_dec_ref(v_e_u2081_3_);
lean_dec_ref(v_g_2_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_DSimproc_andThen___boxed(lean_object* v_f_31_, lean_object* v_g_32_, lean_object* v_e_u2081_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimproc_andThen(v_f_31_, v_g_32_, v_e_u2081_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v_a_42_);
lean_dec_ref(v_a_41_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
lean_dec(v_a_34_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0(lean_object* v_f_45_, lean_object* v_g_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = lean_box(0);
lean_inc(v___y_56_);
lean_inc_ref(v___y_55_);
lean_inc(v___y_54_);
lean_inc_ref(v___y_53_);
lean_inc(v___y_52_);
lean_inc_ref(v___y_51_);
lean_inc(v___y_50_);
lean_inc_ref(v___y_49_);
lean_inc(v___y_48_);
lean_inc_ref(v___y_47_);
v___x_59_ = lean_apply_11(v_f_45_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, lean_box(0));
if (lean_ptr_tag(v___x_59_) == 0)
{
lean_object* v_a_60_; 
v_a_60_ = lean_ctor_get(v___x_59_, 0);
lean_inc(v_a_60_);
if (lean_obj_tag(v_a_60_) == 0)
{
uint8_t v_done_61_; 
v_done_61_ = lean_ctor_get_uint8(v_a_60_, 0);
lean_dec_ref_known(v_a_60_, 0);
if (v_done_61_ == 0)
{
lean_object* v___x_62_; 
lean_dec_ref_known(v___x_59_, 1);
lean_inc(v___y_56_);
lean_inc_ref(v___y_55_);
lean_inc(v___y_54_);
lean_inc_ref(v___y_53_);
lean_inc(v___y_52_);
lean_inc_ref(v___y_51_);
lean_inc(v___y_50_);
lean_inc_ref(v___y_49_);
lean_inc(v___y_48_);
v___x_62_ = lean_apply_12(v_g_46_, v___x_58_, v___y_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_62_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_62_);
lean_dec_ref(v___x_62_);
return _res;
}
else
{
lean_dec_ref(v___y_47_);
lean_dec_ref(v_g_46_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_59_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_59_);
lean_dec_ref(v___x_59_);
return _res;
}
}
else
{
uint8_t v_done_63_; 
lean_dec_ref(v___y_47_);
v_done_63_ = lean_ctor_get_uint8(v_a_60_, sizeof(void*)*1);
if (v_done_63_ == 0)
{
lean_object* v_e_x27_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_75_; 
lean_dec_ref_known(v___x_59_, 1);
v_e_x27_64_ = lean_ctor_get(v_a_60_, 0);
v_isSharedCheck_75_ = !lean_is_exclusive(v_a_60_);
if (v_isSharedCheck_75_ == 0)
{
v___x_66_ = v_a_60_;
v_isShared_67_ = v_isSharedCheck_75_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_e_x27_64_);
lean_dec(v_a_60_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_75_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___x_68_; 
lean_inc(v___y_56_);
lean_inc_ref(v___y_55_);
lean_inc(v___y_54_);
lean_inc_ref(v___y_53_);
lean_inc(v___y_52_);
lean_inc_ref(v___y_51_);
lean_inc(v___y_50_);
lean_inc_ref(v___y_49_);
lean_inc(v___y_48_);
lean_inc_ref(v_e_x27_64_);
v___x_68_ = lean_apply_12(v_g_46_, v___x_58_, v_e_x27_64_, v___y_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, lean_box(0));
if (lean_ptr_tag(v___x_68_) == 0)
{
lean_object* v_a_69_; 
v_a_69_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_a_69_);
if (lean_obj_tag(v_a_69_) == 0)
{
uint8_t v_done_70_; lean_object* v___x_72_; 
lean_dec_ref_known(v___x_68_, 1);
v_done_70_ = lean_ctor_get_uint8(v_a_69_, 0);
lean_dec_ref_known(v_a_69_, 0);
if (v_isShared_67_ == 0)
{
v___x_72_ = v___x_66_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v_e_x27_64_);
v___x_72_ = v_reuseFailAlloc_74_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
uint8_t v_tag_73_; 
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v_done_70_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v___x_72_, v_tag_73_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_69_, 1);
lean_del_object(v___x_66_);
lean_dec_ref(v_e_x27_64_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_68_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_68_);
lean_dec_ref(v___x_68_);
return _res;
}
}
else
{
lean_del_object(v___x_66_);
lean_dec_ref(v_e_x27_64_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_68_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_68_);
lean_dec_ref(v___x_68_);
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_60_, 1);
lean_dec_ref(v_g_46_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_59_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_59_);
lean_dec_ref(v___x_59_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_47_);
lean_dec_ref(v_g_46_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_59_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_59_);
lean_dec_ref(v___x_59_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0___boxed(lean_object* v_f_76_, lean_object* v_g_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0(v_f_76_, v_g_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
return v_res_89_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimproc_orElse(lean_object* v_f_92_, lean_object* v_g_93_, lean_object* v_e_u2081_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v___x_105_; 
lean_inc(v_a_103_);
lean_inc_ref(v_a_102_);
lean_inc(v_a_101_);
lean_inc_ref(v_a_100_);
lean_inc(v_a_99_);
lean_inc_ref(v_a_98_);
lean_inc(v_a_97_);
lean_inc_ref(v_a_96_);
lean_inc(v_a_95_);
lean_inc_ref(v_e_u2081_94_);
v___x_105_ = lean_apply_11(v_f_92_, v_e_u2081_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, lean_box(0));
if (lean_ptr_tag(v___x_105_) == 0)
{
lean_object* v_a_106_; 
v_a_106_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_a_106_);
if (lean_obj_tag(v_a_106_) == 0)
{
uint8_t v_done_107_; 
v_done_107_ = lean_ctor_get_uint8(v_a_106_, 0);
lean_dec_ref_known(v_a_106_, 0);
if (v_done_107_ == 0)
{
lean_object* v___x_108_; 
lean_dec_ref_known(v___x_105_, 1);
lean_inc(v_a_103_);
lean_inc_ref(v_a_102_);
lean_inc(v_a_101_);
lean_inc_ref(v_a_100_);
lean_inc(v_a_99_);
lean_inc_ref(v_a_98_);
lean_inc(v_a_97_);
lean_inc_ref(v_a_96_);
lean_inc(v_a_95_);
v___x_108_ = lean_apply_11(v_g_93_, v_e_u2081_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_108_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_108_);
lean_dec_ref(v___x_108_);
return _res;
}
else
{
lean_dec_ref(v_e_u2081_94_);
lean_dec_ref(v_g_93_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_105_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_105_);
lean_dec_ref(v___x_105_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_106_, 1);
lean_dec_ref(v_e_u2081_94_);
lean_dec_ref(v_g_93_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_105_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_105_);
lean_dec_ref(v___x_105_);
return _res;
}
}
else
{
lean_dec_ref(v_e_u2081_94_);
lean_dec_ref(v_g_93_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_105_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_105_);
lean_dec_ref(v___x_105_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_DSimproc_orElse___boxed(lean_object* v_f_109_, lean_object* v_g_110_, lean_object* v_e_u2081_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimproc_orElse(v_f_109_, v_g_110_, v_e_u2081_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v_a_120_);
lean_dec_ref(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
return v_res_122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0(lean_object* v_f_123_, lean_object* v_g_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = lean_box(0);
lean_inc(v___y_134_);
lean_inc_ref(v___y_133_);
lean_inc(v___y_132_);
lean_inc_ref(v___y_131_);
lean_inc(v___y_130_);
lean_inc_ref(v___y_129_);
lean_inc(v___y_128_);
lean_inc_ref(v___y_127_);
lean_inc(v___y_126_);
lean_inc_ref(v___y_125_);
v___x_137_ = lean_apply_11(v_f_123_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, lean_box(0));
if (lean_ptr_tag(v___x_137_) == 0)
{
lean_object* v_a_138_; 
v_a_138_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_a_138_);
if (lean_obj_tag(v_a_138_) == 0)
{
uint8_t v_done_139_; 
v_done_139_ = lean_ctor_get_uint8(v_a_138_, 0);
lean_dec_ref_known(v_a_138_, 0);
if (v_done_139_ == 0)
{
lean_object* v___x_140_; 
lean_dec_ref_known(v___x_137_, 1);
lean_inc(v___y_134_);
lean_inc_ref(v___y_133_);
lean_inc(v___y_132_);
lean_inc_ref(v___y_131_);
lean_inc(v___y_130_);
lean_inc_ref(v___y_129_);
lean_inc(v___y_128_);
lean_inc_ref(v___y_127_);
lean_inc(v___y_126_);
v___x_140_ = lean_apply_12(v_g_124_, v___x_136_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_140_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_140_);
lean_dec_ref(v___x_140_);
return _res;
}
else
{
lean_dec_ref(v___y_125_);
lean_dec_ref(v_g_124_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_137_);
lean_dec_ref(v___x_137_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_138_, 1);
lean_dec_ref(v___y_125_);
lean_dec_ref(v_g_124_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_137_);
lean_dec_ref(v___x_137_);
return _res;
}
}
else
{
lean_dec_ref(v___y_125_);
lean_dec_ref(v_g_124_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_137_);
lean_dec_ref(v___x_137_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0___boxed(lean_object* v_f_141_, lean_object* v_g_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_){
_start:
{
lean_object* v_res_154_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0(v_f_141_, v_g_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec_ref(v___y_149_);
lean_dec(v___y_148_);
lean_dec_ref(v___y_147_);
lean_dec(v___y_146_);
lean_dec_ref(v___y_145_);
lean_dec(v___y_144_);
return v_res_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimproc_tryCatch(lean_object* v_f_157_, lean_object* v_e_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v___x_169_; 
lean_inc(v_a_167_);
lean_inc_ref(v_a_166_);
lean_inc(v_a_165_);
lean_inc_ref(v_a_164_);
lean_inc(v_a_163_);
lean_inc_ref(v_a_162_);
lean_inc(v_a_161_);
lean_inc_ref(v_a_160_);
lean_inc(v_a_159_);
v___x_169_ = lean_apply_11(v_f_157_, v_e_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, lean_box(0));
if (lean_ptr_tag(v___x_169_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_169_);
lean_dec_ref(v___x_169_);
return _res;
}
else
{
lean_object* v_a_170_; uint8_t v___x_171_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
v___x_171_ = l_Lean_Exception_isInterrupt(v_a_170_);
if (v___x_171_ == 0)
{
uint8_t v___x_172_; 
v___x_172_ = l_Lean_Exception_isRuntime(v_a_170_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; uint8_t v_tag_174_; 
lean_dec_ref_known(v___x_169_, 1);
v___x_173_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_173_, 0, v___x_172_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_169_);
lean_dec_ref(v___x_169_);
return _res;
}
}
else
{
lean_dec(v_a_170_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_169_);
lean_dec_ref(v___x_169_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_DSimproc_tryCatch___boxed(lean_object* v_f_175_, lean_object* v_e_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimproc_tryCatch(v_f_175_, v_e_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
return v_res_187_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Result(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_DSimproc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_DSimp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_DSimp_DSimproc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_DSimp_Result(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_DSimp_DSimproc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_DSimp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_DSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_DSimp_DSimproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_DSimp_DSimproc(builtin);
}
#ifdef __cplusplus
}
#endif
