// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Result
// Imports: public import Lean.Meta.Sym.Simp.SimpM public import Lean.Meta.Sym.InferType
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
lean_object* l_Lean_Meta_Sym_Simp_mkRflResultCD(uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Simp_Result_isRfl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_isRfl___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Simp_mkEqTrans___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkEqTrans___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Simp_mkEqTrans___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkEqTrans___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkEqTrans___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Simp_mkEqTrans___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Sym_Simp_mkEqTrans___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Simp_mkEqTrans___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Simp_mkEqTrans___closed__1_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Simp_mkEqTrans___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTransResult(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkEqTransResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_markAsDone(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_markAsNotDone(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Simp_Result_isRfl(lean_object* v_x_1_){
_start:
{
if (lean_ptr_tag(v_x_1_) == 0)
{
uint8_t v_done_2_; 
v_done_2_ = lean_ctor_get_uint8(v_x_1_, 0);
if (v_done_2_ == 0)
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
else
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_isRfl___boxed(lean_object* v_x_6_){
_start:
{
uint8_t v_res_7_; lean_object* v_r_8_; 
v_res_7_ = l_Lean_Meta_Sym_Simp_Result_isRfl(v_x_6_);
lean_dec_ref(v_x_6_);
v_r_8_ = lean_box(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object* v_e_u2081_14_, lean_object* v_e_u2082_15_, lean_object* v_h_u2081_16_, lean_object* v_e_u2083_17_, lean_object* v_h_u2082_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v___y_26_; uint8_t v___y_27_; 
lean_inc_ref(v_e_u2081_14_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_u2081_14_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
v___y_26_ = _res.v0;
v___y_27_ = _res.v1;
}
if (v___y_27_ == 0)
{
lean_object* v___y_28_; uint8_t v___y_29_; 
lean_inc(v___y_26_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_26_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
if (v___y_29_ == 0)
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v_tag_35_; 
v___x_30_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_mkEqTrans___closed__2));
v___x_31_ = lean_box(0);
v___x_32_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_32_, 0, v___y_28_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
v___x_33_ = l_Lean_mkConst(v___x_30_, v___x_32_);
v___x_34_ = l_Lean_mkApp6(v___x_33_, v___y_26_, v_e_u2081_14_, v_e_u2082_15_, v_e_u2083_17_, v_h_u2081_16_, v_h_u2082_18_);
v_tag_35_ = 0;
struct lean_results_1 _res = {v___x_34_, v_tag_35_};
return _res;
}
else
{
uint8_t v_tag_36_; 
lean_dec(v___y_26_);
lean_dec_ref(v_h_u2082_18_);
lean_dec_ref(v_e_u2083_17_);
lean_dec_ref(v_h_u2081_16_);
lean_dec_ref(v_e_u2082_15_);
lean_dec_ref(v_e_u2081_14_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___y_28_, v_tag_36_};
return _res;
}
}
else
{
lean_dec_ref(v_h_u2082_18_);
lean_dec_ref(v_e_u2083_17_);
lean_dec_ref(v_h_u2081_16_);
lean_dec_ref(v_e_u2082_15_);
lean_dec_ref(v_e_u2081_14_);
struct lean_results_1 _res = {v___y_26_, v___y_27_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans___boxed(lean_object* v_e_u2081_37_, lean_object* v_e_u2082_38_, lean_object* v_h_u2081_39_, lean_object* v_e_u2083_40_, lean_object* v_h_u2082_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_u2081_37_, v_e_u2082_38_, v_h_u2081_39_, v_e_u2083_40_, v_h_u2082_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
lean_dec(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTransResult(lean_object* v_e_u2081_50_, lean_object* v_e_u2082_51_, lean_object* v_h_u2081_52_, lean_object* v_r_u2082_53_, uint8_t v_cd_u2081_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
if (lean_ptr_tag(v_r_u2082_53_) == 0)
{
uint8_t v_done_62_; uint8_t v_contextDependent_63_; uint8_t v___y_65_; 
lean_dec_ref(v_e_u2081_50_);
v_done_62_ = lean_ctor_get_uint8(v_r_u2082_53_, 0);
v_contextDependent_63_ = lean_ctor_get_uint8(v_r_u2082_53_, 1);
lean_dec_ref_known(v_r_u2082_53_, 0);
if (v_cd_u2081_54_ == 0)
{
v___y_65_ = v_contextDependent_63_;
goto v___jp_64_;
}
else
{
v___y_65_ = v_cd_u2081_54_;
goto v___jp_64_;
}
v___jp_64_:
{
lean_object* v___x_66_; uint8_t v_tag_67_; 
v___x_66_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_66_, 0, v_e_u2082_51_);
lean_ctor_set(v___x_66_, 1, v_h_u2081_52_);
lean_ctor_set_uint8(v___x_66_, sizeof(void*)*2, v_done_62_);
lean_ctor_set_uint8(v___x_66_, sizeof(void*)*2 + 1, v___y_65_);
v_tag_67_ = 0;
struct lean_results_1 _res = {v___x_66_, v_tag_67_};
return _res;
}
}
else
{
lean_object* v_e_x27_68_; lean_object* v_proof_69_; uint8_t v_done_70_; uint8_t v_contextDependent_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_84_; 
v_e_x27_68_ = lean_ctor_get(v_r_u2082_53_, 0);
v_proof_69_ = lean_ctor_get(v_r_u2082_53_, 1);
v_done_70_ = lean_ctor_get_uint8(v_r_u2082_53_, sizeof(void*)*2);
v_contextDependent_71_ = lean_ctor_get_uint8(v_r_u2082_53_, sizeof(void*)*2 + 1);
v_isSharedCheck_84_ = !lean_is_exclusive(v_r_u2082_53_);
if (v_isSharedCheck_84_ == 0)
{
v___x_73_ = v_r_u2082_53_;
v_isShared_74_ = v_isSharedCheck_84_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_proof_69_);
lean_inc(v_e_x27_68_);
lean_dec(v_r_u2082_53_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_84_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___y_75_; uint8_t v___y_76_; 
lean_inc_ref(v_e_x27_68_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_u2081_50_, v_e_u2082_51_, v_h_u2081_52_, v_e_x27_68_, v_proof_69_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
v___y_75_ = _res.v0;
v___y_76_ = _res.v1;
}
if (v___y_76_ == 0)
{
uint8_t v___y_78_; 
if (v_cd_u2081_54_ == 0)
{
v___y_78_ = v_contextDependent_71_;
goto v___jp_77_;
}
else
{
v___y_78_ = v_cd_u2081_54_;
goto v___jp_77_;
}
v___jp_77_:
{
lean_object* v___x_80_; 
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___y_75_);
v___x_80_ = v___x_73_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_e_x27_68_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v___y_75_);
lean_ctor_set_uint8(v_reuseFailAlloc_82_, sizeof(void*)*2, v_done_70_);
v___x_80_ = v_reuseFailAlloc_82_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
uint8_t v_tag_81_; 
lean_ctor_set_uint8(v___x_80_, sizeof(void*)*2 + 1, v___y_78_);
v_tag_81_ = 0;
struct lean_results_1 _res = {v___x_80_, v_tag_81_};
return _res;
}
}
}
else
{
uint8_t v_tag_83_; 
lean_del_object(v___x_73_);
lean_dec_ref(v_e_x27_68_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_75_, v_tag_83_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkEqTransResult___boxed(lean_object* v_e_u2081_85_, lean_object* v_e_u2082_86_, lean_object* v_h_u2081_87_, lean_object* v_r_u2082_88_, lean_object* v_cd_u2081_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
uint8_t v_cd_u2081_boxed_97_; lean_object* v_res_98_; 
v_cd_u2081_boxed_97_ = lean_unbox(v_cd_u2081_89_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTransResult(v_e_u2081_85_, v_e_u2082_86_, v_h_u2081_87_, v_r_u2082_88_, v_cd_u2081_boxed_97_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_);
v_res_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_98_, 0, _res.v0);
}
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_markAsDone(lean_object* v_x_99_){
_start:
{
if (lean_ptr_tag(v_x_99_) == 0)
{
uint8_t v_contextDependent_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_108_; 
v_contextDependent_100_ = lean_ctor_get_uint8(v_x_99_, 1);
v_isSharedCheck_108_ = !lean_is_exclusive(v_x_99_);
if (v_isSharedCheck_108_ == 0)
{
v___x_102_ = v_x_99_;
v_isShared_103_ = v_isSharedCheck_108_;
goto v_resetjp_101_;
}
else
{
lean_dec(v_x_99_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_108_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
uint8_t v___x_104_; lean_object* v___x_106_; 
v___x_104_ = 1;
if (v_isShared_103_ == 0)
{
v___x_106_ = v___x_102_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_107_, 1, v_contextDependent_100_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
lean_ctor_set_uint8(v___x_106_, 0, v___x_104_);
return v___x_106_;
}
}
}
else
{
lean_object* v_e_x27_109_; lean_object* v_proof_110_; uint8_t v_contextDependent_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_119_; 
v_e_x27_109_ = lean_ctor_get(v_x_99_, 0);
v_proof_110_ = lean_ctor_get(v_x_99_, 1);
v_contextDependent_111_ = lean_ctor_get_uint8(v_x_99_, sizeof(void*)*2 + 1);
v_isSharedCheck_119_ = !lean_is_exclusive(v_x_99_);
if (v_isSharedCheck_119_ == 0)
{
v___x_113_ = v_x_99_;
v_isShared_114_ = v_isSharedCheck_119_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_proof_110_);
lean_inc(v_e_x27_109_);
lean_dec(v_x_99_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_119_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
uint8_t v___x_115_; lean_object* v___x_117_; 
v___x_115_ = 1;
if (v_isShared_114_ == 0)
{
v___x_117_ = v___x_113_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v_e_x27_109_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v_proof_110_);
lean_ctor_set_uint8(v_reuseFailAlloc_118_, sizeof(void*)*2 + 1, v_contextDependent_111_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
lean_ctor_set_uint8(v___x_117_, sizeof(void*)*2, v___x_115_);
return v___x_117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_markAsNotDone(lean_object* v_x_120_){
_start:
{
if (lean_ptr_tag(v_x_120_) == 0)
{
uint8_t v_contextDependent_121_; lean_object* v___x_122_; 
v_contextDependent_121_ = lean_ctor_get_uint8(v_x_120_, 1);
lean_dec_ref_known(v_x_120_, 0);
v___x_122_ = l_Lean_Meta_Sym_Simp_mkRflResultCD(v_contextDependent_121_);
return v___x_122_;
}
else
{
lean_object* v_e_x27_123_; lean_object* v_proof_124_; uint8_t v_contextDependent_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_133_; 
v_e_x27_123_ = lean_ctor_get(v_x_120_, 0);
v_proof_124_ = lean_ctor_get(v_x_120_, 1);
v_contextDependent_125_ = lean_ctor_get_uint8(v_x_120_, sizeof(void*)*2 + 1);
v_isSharedCheck_133_ = !lean_is_exclusive(v_x_120_);
if (v_isSharedCheck_133_ == 0)
{
v___x_127_ = v_x_120_;
v_isShared_128_ = v_isSharedCheck_133_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_proof_124_);
lean_inc(v_e_x27_123_);
lean_dec(v_x_120_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_133_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
uint8_t v___x_129_; lean_object* v___x_131_; 
v___x_129_ = 0;
if (v_isShared_128_ == 0)
{
v___x_131_ = v___x_127_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_e_x27_123_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_proof_124_);
lean_ctor_set_uint8(v_reuseFailAlloc_132_, sizeof(void*)*2 + 1, v_contextDependent_125_);
v___x_131_ = v_reuseFailAlloc_132_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_ctor_set_uint8(v___x_131_, sizeof(void*)*2, v___x_129_);
return v___x_131_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr(lean_object* v_x_134_, lean_object* v_x_135_){
_start:
{
if (lean_ptr_tag(v_x_135_) == 0)
{
lean_inc_ref(v_x_134_);
return v_x_134_;
}
else
{
lean_object* v_e_x27_136_; 
v_e_x27_136_ = lean_ctor_get(v_x_135_, 0);
lean_inc_ref(v_e_x27_136_);
return v_e_x27_136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr___boxed(lean_object* v_x_137_, lean_object* v_x_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_x_137_, v_x_138_);
lean_dec_ref(v_x_138_);
lean_dec_ref(v_x_137_);
return v_res_139_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Result(builtin);
}
#ifdef __cplusplus
}
#endif
