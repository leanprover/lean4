// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Simproc
// Imports: public import Lean.Meta.Sym.Simp.Result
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
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Simproc_andThen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Simproc_andThen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Simp_instAndThenSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_instAndThenSimproc___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_instAndThenSimproc___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_Simp_instAndThenSimproc = (const lean_object*)&l_Lean_Meta_Sym_Simp_instAndThenSimproc___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Simproc_orElse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Simproc_orElse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Simp_instOrElseSimproc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_instOrElseSimproc___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_instOrElseSimproc___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_Simp_instOrElseSimproc = (const lean_object*)&l_Lean_Meta_Sym_Simp_instOrElseSimproc___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Simproc_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Simproc_tryCatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Simproc_andThen(lean_object* v_f_1_, lean_object* v_g_2_, lean_object* v_e_u2081_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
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
if (v_done_16_ == 0)
{
uint8_t v_contextDependent_17_; lean_object* v___x_18_; 
lean_dec_ref_known(v___x_14_, 1);
v_contextDependent_17_ = lean_ctor_get_uint8(v_a_15_, 1);
lean_dec_ref_known(v_a_15_, 0);
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
v___x_18_ = lean_apply_11(v_g_2_, v_e_u2081_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
if (lean_ptr_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; uint8_t v___y_21_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
if (v_contextDependent_17_ == 0)
{
lean_dec(v_a_19_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_18_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_18_);
lean_dec_ref(v___x_18_);
return _res;
}
else
{
if (lean_obj_tag(v_a_19_) == 0)
{
uint8_t v_contextDependent_24_; 
v_contextDependent_24_ = lean_ctor_get_uint8(v_a_19_, 1);
v___y_21_ = v_contextDependent_24_;
goto v___jp_20_;
}
else
{
uint8_t v_contextDependent_25_; 
v_contextDependent_25_ = lean_ctor_get_uint8(v_a_19_, sizeof(void*)*2 + 1);
v___y_21_ = v_contextDependent_25_;
goto v___jp_20_;
}
}
v___jp_20_:
{
if (v___y_21_ == 0)
{
lean_object* v___x_22_; uint8_t v_tag_23_; 
lean_dec_ref_known(v___x_18_, 1);
v___x_22_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_19_);
v_tag_23_ = 0;
struct lean_results_1 _res = {v___x_22_, v_tag_23_};
return _res;
}
else
{
lean_dec(v_a_19_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_18_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_18_);
lean_dec_ref(v___x_18_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_18_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_18_);
lean_dec_ref(v___x_18_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_15_, 0);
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
uint8_t v_done_26_; 
v_done_26_ = lean_ctor_get_uint8(v_a_15_, sizeof(void*)*2);
if (v_done_26_ == 0)
{
lean_object* v_e_x27_27_; lean_object* v_proof_28_; uint8_t v_contextDependent_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_60_; 
lean_dec_ref_known(v___x_14_, 1);
v_e_x27_27_ = lean_ctor_get(v_a_15_, 0);
v_proof_28_ = lean_ctor_get(v_a_15_, 1);
v_contextDependent_29_ = lean_ctor_get_uint8(v_a_15_, sizeof(void*)*2 + 1);
v_isSharedCheck_60_ = !lean_is_exclusive(v_a_15_);
if (v_isSharedCheck_60_ == 0)
{
v___x_31_ = v_a_15_;
v_isShared_32_ = v_isSharedCheck_60_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_proof_28_);
lean_inc(v_e_x27_27_);
lean_dec(v_a_15_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_60_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; 
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_e_x27_27_);
v___x_33_ = lean_apply_11(v_g_2_, v_e_x27_27_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
if (lean_ptr_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_a_34_);
lean_dec_ref_known(v___x_33_, 1);
if (lean_obj_tag(v_a_34_) == 0)
{
uint8_t v_done_35_; uint8_t v_contextDependent_36_; uint8_t v___y_38_; 
lean_dec_ref(v_e_u2081_3_);
v_done_35_ = lean_ctor_get_uint8(v_a_34_, 0);
v_contextDependent_36_ = lean_ctor_get_uint8(v_a_34_, 1);
lean_dec_ref_known(v_a_34_, 0);
if (v_contextDependent_29_ == 0)
{
v___y_38_ = v_contextDependent_36_;
goto v___jp_37_;
}
else
{
v___y_38_ = v_contextDependent_29_;
goto v___jp_37_;
}
v___jp_37_:
{
lean_object* v___x_40_; 
if (v_isShared_32_ == 0)
{
v___x_40_ = v___x_31_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v_e_x27_27_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v_proof_28_);
v___x_40_ = v_reuseFailAlloc_42_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
uint8_t v_tag_41_; 
lean_ctor_set_uint8(v___x_40_, sizeof(void*)*2, v_done_35_);
lean_ctor_set_uint8(v___x_40_, sizeof(void*)*2 + 1, v___y_38_);
v_tag_41_ = 0;
struct lean_results_1 _res = {v___x_40_, v_tag_41_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_43_; lean_object* v_proof_44_; uint8_t v_done_45_; uint8_t v_contextDependent_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_59_; 
lean_del_object(v___x_31_);
v_e_x27_43_ = lean_ctor_get(v_a_34_, 0);
v_proof_44_ = lean_ctor_get(v_a_34_, 1);
v_done_45_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*2);
v_contextDependent_46_ = lean_ctor_get_uint8(v_a_34_, sizeof(void*)*2 + 1);
v_isSharedCheck_59_ = !lean_is_exclusive(v_a_34_);
if (v_isSharedCheck_59_ == 0)
{
v___x_48_ = v_a_34_;
v_isShared_49_ = v_isSharedCheck_59_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_proof_44_);
lean_inc(v_e_x27_43_);
lean_dec(v_a_34_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_59_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___y_50_; uint8_t v___y_51_; 
lean_inc_ref(v_e_x27_43_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_u2081_3_, v_e_x27_27_, v_proof_28_, v_e_x27_43_, v_proof_44_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
if (v___y_51_ == 0)
{
uint8_t v___y_53_; 
if (v_contextDependent_29_ == 0)
{
v___y_53_ = v_contextDependent_46_;
goto v___jp_52_;
}
else
{
v___y_53_ = v_contextDependent_29_;
goto v___jp_52_;
}
v___jp_52_:
{
lean_object* v___x_55_; 
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 1, v___y_50_);
v___x_55_ = v___x_48_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v_e_x27_43_);
lean_ctor_set(v_reuseFailAlloc_57_, 1, v___y_50_);
lean_ctor_set_uint8(v_reuseFailAlloc_57_, sizeof(void*)*2, v_done_45_);
v___x_55_ = v_reuseFailAlloc_57_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
uint8_t v_tag_56_; 
lean_ctor_set_uint8(v___x_55_, sizeof(void*)*2 + 1, v___y_53_);
v_tag_56_ = 0;
struct lean_results_1 _res = {v___x_55_, v_tag_56_};
return _res;
}
}
}
else
{
uint8_t v_tag_58_; 
lean_del_object(v___x_48_);
lean_dec_ref(v_e_x27_43_);
v_tag_58_ = 1;
struct lean_results_1 _res = {v___y_50_, v_tag_58_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_31_);
lean_dec_ref(v_proof_28_);
lean_dec_ref(v_e_x27_27_);
lean_dec_ref(v_e_u2081_3_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_33_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_33_);
lean_dec_ref(v___x_33_);
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_15_, 2);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Simproc_andThen___boxed(lean_object* v_f_61_, lean_object* v_g_62_, lean_object* v_e_u2081_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Simproc_andThen(v_f_61_, v_g_62_, v_e_u2081_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0(lean_object* v_f_75_, lean_object* v_g_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_box(0);
lean_inc(v___y_86_);
lean_inc_ref(v___y_85_);
lean_inc(v___y_84_);
lean_inc_ref(v___y_83_);
lean_inc(v___y_82_);
lean_inc_ref(v___y_81_);
lean_inc(v___y_80_);
lean_inc_ref(v___y_79_);
lean_inc(v___y_78_);
lean_inc_ref(v___y_77_);
v___x_89_ = lean_apply_11(v_f_75_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, lean_box(0));
if (lean_ptr_tag(v___x_89_) == 0)
{
lean_object* v_a_90_; 
v_a_90_ = lean_ctor_get(v___x_89_, 0);
lean_inc(v_a_90_);
if (lean_obj_tag(v_a_90_) == 0)
{
uint8_t v_done_91_; 
v_done_91_ = lean_ctor_get_uint8(v_a_90_, 0);
if (v_done_91_ == 0)
{
uint8_t v_contextDependent_92_; lean_object* v___x_93_; 
lean_dec_ref_known(v___x_89_, 1);
v_contextDependent_92_ = lean_ctor_get_uint8(v_a_90_, 1);
lean_dec_ref_known(v_a_90_, 0);
lean_inc(v___y_86_);
lean_inc_ref(v___y_85_);
lean_inc(v___y_84_);
lean_inc_ref(v___y_83_);
lean_inc(v___y_82_);
lean_inc_ref(v___y_81_);
lean_inc(v___y_80_);
lean_inc_ref(v___y_79_);
lean_inc(v___y_78_);
v___x_93_ = lean_apply_12(v_g_76_, v___x_88_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, lean_box(0));
if (lean_ptr_tag(v___x_93_) == 0)
{
lean_object* v_a_94_; uint8_t v___y_96_; 
v_a_94_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_a_94_);
if (v_contextDependent_92_ == 0)
{
lean_dec(v_a_94_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_93_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_93_);
lean_dec_ref(v___x_93_);
return _res;
}
else
{
if (lean_obj_tag(v_a_94_) == 0)
{
uint8_t v_contextDependent_99_; 
v_contextDependent_99_ = lean_ctor_get_uint8(v_a_94_, 1);
v___y_96_ = v_contextDependent_99_;
goto v___jp_95_;
}
else
{
uint8_t v_contextDependent_100_; 
v_contextDependent_100_ = lean_ctor_get_uint8(v_a_94_, sizeof(void*)*2 + 1);
v___y_96_ = v_contextDependent_100_;
goto v___jp_95_;
}
}
v___jp_95_:
{
if (v___y_96_ == 0)
{
lean_object* v___x_97_; uint8_t v_tag_98_; 
lean_dec_ref_known(v___x_93_, 1);
v___x_97_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_94_);
v_tag_98_ = 0;
struct lean_results_1 _res = {v___x_97_, v_tag_98_};
return _res;
}
else
{
lean_dec(v_a_94_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_93_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_93_);
lean_dec_ref(v___x_93_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_93_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_93_);
lean_dec_ref(v___x_93_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_90_, 0);
lean_dec_ref(v___y_77_);
lean_dec_ref(v_g_76_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_89_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_89_);
lean_dec_ref(v___x_89_);
return _res;
}
}
else
{
uint8_t v_done_101_; 
v_done_101_ = lean_ctor_get_uint8(v_a_90_, sizeof(void*)*2);
if (v_done_101_ == 0)
{
lean_object* v_e_x27_102_; lean_object* v_proof_103_; uint8_t v_contextDependent_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_135_; 
lean_dec_ref_known(v___x_89_, 1);
v_e_x27_102_ = lean_ctor_get(v_a_90_, 0);
v_proof_103_ = lean_ctor_get(v_a_90_, 1);
v_contextDependent_104_ = lean_ctor_get_uint8(v_a_90_, sizeof(void*)*2 + 1);
v_isSharedCheck_135_ = !lean_is_exclusive(v_a_90_);
if (v_isSharedCheck_135_ == 0)
{
v___x_106_ = v_a_90_;
v_isShared_107_ = v_isSharedCheck_135_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_proof_103_);
lean_inc(v_e_x27_102_);
lean_dec(v_a_90_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_135_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v___x_108_; 
lean_inc(v___y_86_);
lean_inc_ref(v___y_85_);
lean_inc(v___y_84_);
lean_inc_ref(v___y_83_);
lean_inc(v___y_82_);
lean_inc_ref(v___y_81_);
lean_inc(v___y_80_);
lean_inc_ref(v___y_79_);
lean_inc(v___y_78_);
lean_inc_ref(v_e_x27_102_);
v___x_108_ = lean_apply_12(v_g_76_, v___x_88_, v_e_x27_102_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, lean_box(0));
if (lean_ptr_tag(v___x_108_) == 0)
{
lean_object* v_a_109_; 
v_a_109_ = lean_ctor_get(v___x_108_, 0);
lean_inc(v_a_109_);
lean_dec_ref_known(v___x_108_, 1);
if (lean_obj_tag(v_a_109_) == 0)
{
uint8_t v_done_110_; uint8_t v_contextDependent_111_; uint8_t v___y_113_; 
lean_dec_ref(v___y_77_);
v_done_110_ = lean_ctor_get_uint8(v_a_109_, 0);
v_contextDependent_111_ = lean_ctor_get_uint8(v_a_109_, 1);
lean_dec_ref_known(v_a_109_, 0);
if (v_contextDependent_104_ == 0)
{
v___y_113_ = v_contextDependent_111_;
goto v___jp_112_;
}
else
{
v___y_113_ = v_contextDependent_104_;
goto v___jp_112_;
}
v___jp_112_:
{
lean_object* v___x_115_; 
if (v_isShared_107_ == 0)
{
v___x_115_ = v___x_106_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_e_x27_102_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v_proof_103_);
v___x_115_ = v_reuseFailAlloc_117_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
uint8_t v_tag_116_; 
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*2, v_done_110_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*2 + 1, v___y_113_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_115_, v_tag_116_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_118_; lean_object* v_proof_119_; uint8_t v_done_120_; uint8_t v_contextDependent_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_134_; 
lean_del_object(v___x_106_);
v_e_x27_118_ = lean_ctor_get(v_a_109_, 0);
v_proof_119_ = lean_ctor_get(v_a_109_, 1);
v_done_120_ = lean_ctor_get_uint8(v_a_109_, sizeof(void*)*2);
v_contextDependent_121_ = lean_ctor_get_uint8(v_a_109_, sizeof(void*)*2 + 1);
v_isSharedCheck_134_ = !lean_is_exclusive(v_a_109_);
if (v_isSharedCheck_134_ == 0)
{
v___x_123_ = v_a_109_;
v_isShared_124_ = v_isSharedCheck_134_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_proof_119_);
lean_inc(v_e_x27_118_);
lean_dec(v_a_109_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_134_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___y_125_; uint8_t v___y_126_; 
lean_inc_ref(v_e_x27_118_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_77_, v_e_x27_102_, v_proof_103_, v_e_x27_118_, v_proof_119_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
uint8_t v___y_128_; 
if (v_contextDependent_104_ == 0)
{
v___y_128_ = v_contextDependent_121_;
goto v___jp_127_;
}
else
{
v___y_128_ = v_contextDependent_104_;
goto v___jp_127_;
}
v___jp_127_:
{
lean_object* v___x_130_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___y_125_);
v___x_130_ = v___x_123_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_e_x27_118_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v___y_125_);
lean_ctor_set_uint8(v_reuseFailAlloc_132_, sizeof(void*)*2, v_done_120_);
v___x_130_ = v_reuseFailAlloc_132_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
uint8_t v_tag_131_; 
lean_ctor_set_uint8(v___x_130_, sizeof(void*)*2 + 1, v___y_128_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___x_130_, v_tag_131_};
return _res;
}
}
}
else
{
uint8_t v_tag_133_; 
lean_del_object(v___x_123_);
lean_dec_ref(v_e_x27_118_);
v_tag_133_ = 1;
struct lean_results_1 _res = {v___y_125_, v_tag_133_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_106_);
lean_dec_ref(v_proof_103_);
lean_dec_ref(v_e_x27_102_);
lean_dec_ref(v___y_77_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_108_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_108_);
lean_dec_ref(v___x_108_);
return _res;
}
}
}
else
{
lean_dec_ref_known(v_a_90_, 2);
lean_dec_ref(v___y_77_);
lean_dec_ref(v_g_76_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_89_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_89_);
lean_dec_ref(v___x_89_);
return _res;
}
}
}
else
{
lean_dec_ref(v___y_77_);
lean_dec_ref(v_g_76_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_89_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_89_);
lean_dec_ref(v___x_89_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0___boxed(lean_object* v_f_136_, lean_object* v_g_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0(v_f_136_, v_g_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Simproc_orElse(lean_object* v_f_152_, lean_object* v_g_153_, lean_object* v_e_u2081_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
lean_object* v___x_165_; 
lean_inc(v_a_163_);
lean_inc_ref(v_a_162_);
lean_inc(v_a_161_);
lean_inc_ref(v_a_160_);
lean_inc(v_a_159_);
lean_inc_ref(v_a_158_);
lean_inc(v_a_157_);
lean_inc_ref(v_a_156_);
lean_inc(v_a_155_);
lean_inc_ref(v_e_u2081_154_);
v___x_165_ = lean_apply_11(v_f_152_, v_e_u2081_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, lean_box(0));
if (lean_ptr_tag(v___x_165_) == 0)
{
lean_object* v_a_166_; 
v_a_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_a_166_);
if (lean_obj_tag(v_a_166_) == 0)
{
uint8_t v_done_167_; 
v_done_167_ = lean_ctor_get_uint8(v_a_166_, 0);
if (v_done_167_ == 0)
{
uint8_t v_contextDependent_168_; lean_object* v___x_169_; 
lean_dec_ref_known(v___x_165_, 1);
v_contextDependent_168_ = lean_ctor_get_uint8(v_a_166_, 1);
lean_dec_ref_known(v_a_166_, 0);
lean_inc(v_a_163_);
lean_inc_ref(v_a_162_);
lean_inc(v_a_161_);
lean_inc_ref(v_a_160_);
lean_inc(v_a_159_);
lean_inc_ref(v_a_158_);
lean_inc(v_a_157_);
lean_inc_ref(v_a_156_);
lean_inc(v_a_155_);
v___x_169_ = lean_apply_11(v_g_153_, v_e_u2081_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, lean_box(0));
if (lean_ptr_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; uint8_t v___y_172_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
if (v_contextDependent_168_ == 0)
{
lean_dec(v_a_170_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_169_);
lean_dec_ref(v___x_169_);
return _res;
}
else
{
if (lean_obj_tag(v_a_170_) == 0)
{
uint8_t v_contextDependent_175_; 
v_contextDependent_175_ = lean_ctor_get_uint8(v_a_170_, 1);
v___y_172_ = v_contextDependent_175_;
goto v___jp_171_;
}
else
{
uint8_t v_contextDependent_176_; 
v_contextDependent_176_ = lean_ctor_get_uint8(v_a_170_, sizeof(void*)*2 + 1);
v___y_172_ = v_contextDependent_176_;
goto v___jp_171_;
}
}
v___jp_171_:
{
if (v___y_172_ == 0)
{
lean_object* v___x_173_; uint8_t v_tag_174_; 
lean_dec_ref_known(v___x_169_, 1);
v___x_173_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_170_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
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
lean_dec_ref_known(v_a_166_, 0);
lean_dec_ref(v_e_u2081_154_);
lean_dec_ref(v_g_153_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_165_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_165_);
lean_dec_ref(v___x_165_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_166_, 2);
lean_dec_ref(v_e_u2081_154_);
lean_dec_ref(v_g_153_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_165_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_165_);
lean_dec_ref(v___x_165_);
return _res;
}
}
else
{
lean_dec_ref(v_e_u2081_154_);
lean_dec_ref(v_g_153_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_165_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_165_);
lean_dec_ref(v___x_165_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Simproc_orElse___boxed(lean_object* v_f_177_, lean_object* v_g_178_, lean_object* v_e_u2081_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_res_190_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Simproc_orElse(v_f_177_, v_g_178_, v_e_u2081_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v_a_188_);
lean_dec_ref(v_a_187_);
lean_dec(v_a_186_);
lean_dec_ref(v_a_185_);
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
lean_dec(v_a_182_);
lean_dec_ref(v_a_181_);
lean_dec(v_a_180_);
return v_res_190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0(lean_object* v_f_191_, lean_object* v_g_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = lean_box(0);
lean_inc(v___y_202_);
lean_inc_ref(v___y_201_);
lean_inc(v___y_200_);
lean_inc_ref(v___y_199_);
lean_inc(v___y_198_);
lean_inc_ref(v___y_197_);
lean_inc(v___y_196_);
lean_inc_ref(v___y_195_);
lean_inc(v___y_194_);
lean_inc_ref(v___y_193_);
v___x_205_ = lean_apply_11(v_f_191_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_, lean_box(0));
if (lean_ptr_tag(v___x_205_) == 0)
{
lean_object* v_a_206_; 
v_a_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_a_206_);
if (lean_obj_tag(v_a_206_) == 0)
{
uint8_t v_done_207_; 
v_done_207_ = lean_ctor_get_uint8(v_a_206_, 0);
if (v_done_207_ == 0)
{
uint8_t v_contextDependent_208_; lean_object* v___x_209_; 
lean_dec_ref_known(v___x_205_, 1);
v_contextDependent_208_ = lean_ctor_get_uint8(v_a_206_, 1);
lean_dec_ref_known(v_a_206_, 0);
lean_inc(v___y_202_);
lean_inc_ref(v___y_201_);
lean_inc(v___y_200_);
lean_inc_ref(v___y_199_);
lean_inc(v___y_198_);
lean_inc_ref(v___y_197_);
lean_inc(v___y_196_);
lean_inc_ref(v___y_195_);
lean_inc(v___y_194_);
v___x_209_ = lean_apply_12(v_g_192_, v___x_204_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_, lean_box(0));
if (lean_ptr_tag(v___x_209_) == 0)
{
lean_object* v_a_210_; uint8_t v___y_212_; 
v_a_210_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_a_210_);
if (v_contextDependent_208_ == 0)
{
lean_dec(v_a_210_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_209_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_209_);
lean_dec_ref(v___x_209_);
return _res;
}
else
{
if (lean_obj_tag(v_a_210_) == 0)
{
uint8_t v_contextDependent_215_; 
v_contextDependent_215_ = lean_ctor_get_uint8(v_a_210_, 1);
v___y_212_ = v_contextDependent_215_;
goto v___jp_211_;
}
else
{
uint8_t v_contextDependent_216_; 
v_contextDependent_216_ = lean_ctor_get_uint8(v_a_210_, sizeof(void*)*2 + 1);
v___y_212_ = v_contextDependent_216_;
goto v___jp_211_;
}
}
v___jp_211_:
{
if (v___y_212_ == 0)
{
lean_object* v___x_213_; uint8_t v_tag_214_; 
lean_dec_ref_known(v___x_209_, 1);
v___x_213_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_210_);
v_tag_214_ = 0;
struct lean_results_1 _res = {v___x_213_, v_tag_214_};
return _res;
}
else
{
lean_dec(v_a_210_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_209_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_209_);
lean_dec_ref(v___x_209_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_209_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_209_);
lean_dec_ref(v___x_209_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_206_, 0);
lean_dec_ref(v___y_193_);
lean_dec_ref(v_g_192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_205_);
lean_dec_ref(v___x_205_);
return _res;
}
}
else
{
lean_dec_ref_known(v_a_206_, 2);
lean_dec_ref(v___y_193_);
lean_dec_ref(v_g_192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_205_);
lean_dec_ref(v___x_205_);
return _res;
}
}
else
{
lean_dec_ref(v___y_193_);
lean_dec_ref(v_g_192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_205_);
lean_dec_ref(v___x_205_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0___boxed(lean_object* v_f_217_, lean_object* v_g_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0(v_f_217_, v_g_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_Simproc_tryCatch(lean_object* v_f_233_, lean_object* v_e_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
lean_object* v___x_245_; 
lean_inc(v_a_243_);
lean_inc_ref(v_a_242_);
lean_inc(v_a_241_);
lean_inc_ref(v_a_240_);
lean_inc(v_a_239_);
lean_inc_ref(v_a_238_);
lean_inc(v_a_237_);
lean_inc_ref(v_a_236_);
lean_inc(v_a_235_);
v___x_245_ = lean_apply_11(v_f_233_, v_e_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, lean_box(0));
if (lean_ptr_tag(v___x_245_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_245_);
lean_dec_ref(v___x_245_);
return _res;
}
else
{
lean_object* v_a_246_; uint8_t v___x_247_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_a_246_);
v___x_247_ = l_Lean_Exception_isInterrupt(v_a_246_);
if (v___x_247_ == 0)
{
uint8_t v___x_248_; 
v___x_248_ = l_Lean_Exception_isRuntime(v_a_246_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; uint8_t v_tag_250_; 
lean_dec_ref_known(v___x_245_, 1);
v___x_249_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_249_, 0, v___x_248_);
lean_ctor_set_uint8(v___x_249_, 1, v___x_248_);
v_tag_250_ = 0;
struct lean_results_1 _res = {v___x_249_, v_tag_250_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_245_);
lean_dec_ref(v___x_245_);
return _res;
}
}
else
{
lean_dec(v_a_246_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_245_);
lean_dec_ref(v___x_245_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Simproc_tryCatch___boxed(lean_object* v_f_251_, lean_object* v_e_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
lean_object* v_res_263_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Simproc_tryCatch(v_f_251_, v_e_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
v_res_263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_263_, 0, _res.v0);
}
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
lean_dec(v_a_253_);
return v_res_263_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Simproc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Simproc(builtin);
}
#ifdef __cplusplus
}
#endif
