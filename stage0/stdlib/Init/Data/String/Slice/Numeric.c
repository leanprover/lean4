// Lean compiler output
// Module: Init.Data.String.Slice.Numeric
// Imports: public import Init.Data.String.Basic import Init.Data.String.Iterate import Init.Data.String.Slice.Pattern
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Int_negOfNat(lean_object*);
extern lean_object* l_Int_instInhabited;
lean_object* l_panic___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_isNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_isNat___closed__0 = (const lean_object*)&l_String_Slice_isNat___closed__0_value;
LEAN_EXPORT uint8_t l_String_Slice_isNat(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_isNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_slice_to_nat(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_toNat_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_toNat_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_toNat_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Init.Data.String.Slice.Numeric"};
static const lean_object* l_String_Slice_toNat_x21___closed__0 = (const lean_object*)&l_String_Slice_toNat_x21___closed__0_value;
static const lean_string_object l_String_Slice_toNat_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "String.Slice.toNat!"};
static const lean_object* l_String_Slice_toNat_x21___closed__1 = (const lean_object*)&l_String_Slice_toNat_x21___closed__1_value;
static const lean_string_object l_String_Slice_toNat_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Nat expected"};
static const lean_object* l_String_Slice_toNat_x21___closed__2 = (const lean_object*)&l_String_Slice_toNat_x21___closed__2_value;
static lean_once_cell_t l_String_Slice_toNat_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_toNat_x21___closed__3;
LEAN_EXPORT lean_object* l_String_Slice_toNat_x21(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_toNat_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_toNatImpl_x21(lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_isInt(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_isInt___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_toInt_x3f(lean_object*);
static const lean_string_object l_String_Slice_toInt_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Int expected"};
static const lean_object* l_String_Slice_toInt_x21___closed__0 = (const lean_object*)&l_String_Slice_toInt_x21___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_toInt_x21(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg(lean_object* v_s_1_, lean_object* v_a_2_, lean_object* v_b_3_){
_start:
{
lean_object* v_str_4_; lean_object* v_startInclusive_5_; lean_object* v_endExclusive_6_; lean_object* v___x_7_; uint8_t v_decide_8_; 
v_str_4_ = lean_ctor_get(v_s_1_, 0);
v_startInclusive_5_ = lean_ctor_get(v_s_1_, 1);
v_endExclusive_6_ = lean_ctor_get(v_s_1_, 2);
v___x_7_ = lean_nat_sub(v_endExclusive_6_, v_startInclusive_5_);
v_decide_8_ = lean_nat_dec_eq(v_a_2_, v___x_7_);
lean_dec(v___x_7_);
if (v_decide_8_ == 0)
{
lean_object* v_snd_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_40_; 
v_snd_9_ = lean_ctor_get(v_b_3_, 1);
v_isSharedCheck_40_ = !lean_is_exclusive(v_b_3_);
if (v_isSharedCheck_40_ == 0)
{
lean_object* v_unused_41_; 
v_unused_41_ = lean_ctor_get(v_b_3_, 0);
lean_dec(v_unused_41_);
v___x_11_ = v_b_3_;
v_isShared_12_ = v_isSharedCheck_40_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_snd_9_);
lean_dec(v_b_3_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_40_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint32_t v___x_23_; uint32_t v___x_24_; uint8_t v___x_25_; 
v___x_19_ = lean_box(0);
v___x_20_ = lean_nat_add(v_startInclusive_5_, v_a_2_);
lean_dec(v_a_2_);
v___x_21_ = lean_string_utf8_next_fast(v_str_4_, v___x_20_);
v___x_22_ = lean_nat_sub(v___x_21_, v_startInclusive_5_);
v___x_23_ = lean_string_utf8_get_fast(v_str_4_, v___x_20_);
lean_dec(v___x_20_);
v___x_24_ = 95;
v___x_25_ = lean_uint32_dec_eq(v___x_23_, v___x_24_);
if (v___x_25_ == 0)
{
uint32_t v___x_26_; uint8_t v___x_27_; 
v___x_26_ = 48;
v___x_27_ = lean_uint32_dec_le(v___x_26_, v___x_23_);
if (v___x_27_ == 0)
{
lean_dec(v___x_22_);
goto v___jp_13_;
}
else
{
uint32_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 57;
v___x_29_ = lean_uint32_dec_le(v___x_23_, v___x_28_);
if (v___x_29_ == 0)
{
lean_dec(v___x_22_);
goto v___jp_13_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; 
lean_del_object(v___x_11_);
lean_dec(v_snd_9_);
v___x_30_ = lean_box(v___x_27_);
v___x_31_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_31_, 0, v___x_19_);
lean_ctor_set(v___x_31_, 1, v___x_30_);
v_a_2_ = v___x_22_;
v_b_3_ = v___x_31_;
goto _start;
}
}
}
else
{
uint8_t v___x_33_; 
lean_del_object(v___x_11_);
v___x_33_ = lean_unbox(v_snd_9_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
lean_dec(v___x_22_);
v___x_34_ = lean_box(v_decide_8_);
v___x_35_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_35_, 0, v___x_34_);
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v_snd_9_);
return v___x_36_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; 
lean_dec(v_snd_9_);
v___x_37_ = lean_box(v_decide_8_);
v___x_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_19_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
v_a_2_ = v___x_22_;
v_b_3_ = v___x_38_;
goto _start;
}
}
v___jp_13_:
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_17_; 
v___x_14_ = lean_box(v_decide_8_);
v___x_15_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
if (v_isShared_12_ == 0)
{
lean_ctor_set(v___x_11_, 0, v___x_15_);
v___x_17_ = v___x_11_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v___x_15_);
lean_ctor_set(v_reuseFailAlloc_18_, 1, v_snd_9_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
}
else
{
lean_dec(v_a_2_);
return v_b_3_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg___boxed(lean_object* v_s_42_, lean_object* v_a_43_, lean_object* v_b_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg(v_s_42_, v_a_43_, v_b_44_);
lean_dec_ref(v_s_42_);
return v_res_45_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_isNat(lean_object* v_s_50_){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v_fst_54_; 
v___x_51_ = ((lean_object*)(l_String_Slice_isNat___closed__0));
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg(v_s_50_, v___x_52_, v___x_51_);
v_fst_54_ = lean_ctor_get(v___x_53_, 0);
if (lean_obj_tag(v_fst_54_) == 0)
{
lean_object* v_snd_55_; uint8_t v___x_56_; 
v_snd_55_ = lean_ctor_get(v___x_53_, 1);
lean_inc(v_snd_55_);
lean_dec_ref(v___x_53_);
v___x_56_ = lean_unbox(v_snd_55_);
lean_dec(v_snd_55_);
return v___x_56_;
}
else
{
lean_object* v_val_57_; uint8_t v___x_58_; 
lean_inc_ref(v_fst_54_);
lean_dec_ref(v___x_53_);
v_val_57_ = lean_ctor_get(v_fst_54_, 0);
lean_inc(v_val_57_);
lean_dec_ref_known(v_fst_54_, 1);
v___x_58_ = lean_unbox(v_val_57_);
lean_dec(v_val_57_);
return v___x_58_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_isNat___boxed(lean_object* v_s_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_String_Slice_isNat(v_s_59_);
lean_dec_ref(v_s_59_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0(lean_object* v_s_62_, lean_object* v_inst_63_, lean_object* v_R_64_, lean_object* v_a_65_, lean_object* v_b_66_, lean_object* v_c_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___redArg(v_s_62_, v_a_65_, v_b_66_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0___boxed(lean_object* v_s_69_, lean_object* v_inst_70_, lean_object* v_R_71_, lean_object* v_a_72_, lean_object* v_b_73_, lean_object* v_c_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_isNat_spec__0(v_s_69_, v_inst_70_, v_R_71_, v_a_72_, v_b_73_, v_c_74_);
lean_dec_ref(v_s_69_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_toNat_x3f___boxed(lean_object* v_s_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = lean_string_slice_to_nat(v_s_77_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_toNat_x21_spec__0(lean_object* v_msg_79_){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_unsigned_to_nat(0u);
v___x_81_ = lean_panic_fn_borrowed(v___x_80_, v_msg_79_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg(lean_object* v_s_82_, lean_object* v_a_83_, lean_object* v_b_84_){
_start:
{
lean_object* v_str_85_; lean_object* v_startInclusive_86_; lean_object* v_endExclusive_87_; lean_object* v___x_88_; uint8_t v_decide_89_; 
v_str_85_ = lean_ctor_get(v_s_82_, 0);
v_startInclusive_86_ = lean_ctor_get(v_s_82_, 1);
v_endExclusive_87_ = lean_ctor_get(v_s_82_, 2);
v___x_88_ = lean_nat_sub(v_endExclusive_87_, v_startInclusive_86_);
v_decide_89_ = lean_nat_dec_eq(v_a_83_, v___x_88_);
lean_dec(v___x_88_);
if (v_decide_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; uint32_t v___x_93_; uint32_t v___x_94_; uint8_t v___x_95_; 
v___x_90_ = lean_nat_add(v_startInclusive_86_, v_a_83_);
lean_dec(v_a_83_);
v___x_91_ = lean_string_utf8_next_fast(v_str_85_, v___x_90_);
v___x_92_ = lean_nat_sub(v___x_91_, v_startInclusive_86_);
v___x_93_ = lean_string_utf8_get_fast(v_str_85_, v___x_90_);
lean_dec(v___x_90_);
v___x_94_ = 95;
v___x_95_ = lean_uint32_dec_eq(v___x_93_, v___x_94_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_96_ = lean_unsigned_to_nat(10u);
v___x_97_ = lean_nat_mul(v_b_84_, v___x_96_);
lean_dec(v_b_84_);
v___x_98_ = lean_uint32_to_nat(v___x_93_);
v___x_99_ = lean_unsigned_to_nat(48u);
v___x_100_ = lean_nat_sub(v___x_98_, v___x_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_nat_add(v___x_97_, v___x_100_);
lean_dec(v___x_100_);
lean_dec(v___x_97_);
v_a_83_ = v___x_92_;
v_b_84_ = v___x_101_;
goto _start;
}
else
{
v_a_83_ = v___x_92_;
goto _start;
}
}
else
{
lean_dec(v_a_83_);
return v_b_84_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg___boxed(lean_object* v_s_104_, lean_object* v_a_105_, lean_object* v_b_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg(v_s_104_, v_a_105_, v_b_106_);
lean_dec_ref(v_s_104_);
return v_res_107_;
}
}
static lean_object* _init_l_String_Slice_toNat_x21___closed__3(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_111_ = ((lean_object*)(l_String_Slice_toNat_x21___closed__2));
v___x_112_ = lean_unsigned_to_nat(4u);
v___x_113_ = lean_unsigned_to_nat(110u);
v___x_114_ = ((lean_object*)(l_String_Slice_toNat_x21___closed__1));
v___x_115_ = ((lean_object*)(l_String_Slice_toNat_x21___closed__0));
v___x_116_ = l_mkPanicMessageWithDecl(v___x_115_, v___x_114_, v___x_113_, v___x_112_, v___x_111_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_toNat_x21(lean_object* v_s_117_){
_start:
{
uint8_t v___x_118_; 
v___x_118_ = l_String_Slice_isNat(v_s_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_obj_once(&l_String_Slice_toNat_x21___closed__3, &l_String_Slice_toNat_x21___closed__3_once, _init_l_String_Slice_toNat_x21___closed__3);
v___x_120_ = l_panic___at___00String_Slice_toNat_x21_spec__0(v___x_119_);
return v___x_120_;
}
else
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg(v_s_117_, v___x_121_, v___x_121_);
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_toNat_x21___boxed(lean_object* v_s_123_){
_start:
{
lean_object* v_res_124_; 
v_res_124_ = l_String_Slice_toNat_x21(v_s_123_);
lean_dec_ref(v_s_123_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1(lean_object* v_s_125_, lean_object* v_inst_126_, lean_object* v_R_127_, lean_object* v_a_128_, lean_object* v_b_129_, lean_object* v_c_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___redArg(v_s_125_, v_a_128_, v_b_129_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1___boxed(lean_object* v_s_132_, lean_object* v_inst_133_, lean_object* v_R_134_, lean_object* v_a_135_, lean_object* v_b_136_, lean_object* v_c_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_toNat_x21_spec__1(v_s_132_, v_inst_133_, v_R_134_, v_a_135_, v_b_136_, v_c_137_);
lean_dec_ref(v_s_132_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_toNatImpl_x21(lean_object* v_s_139_){
_start:
{
lean_object* v___x_140_; 
lean_inc_ref(v_s_139_);
v___x_140_ = lean_string_slice_to_nat(v_s_139_);
if (lean_obj_tag(v___x_140_) == 0)
{
lean_object* v___x_141_; 
v___x_141_ = l_String_Slice_toNat_x21(v_s_139_);
lean_dec_ref(v_s_139_);
return v___x_141_;
}
else
{
lean_object* v_val_142_; 
lean_dec_ref(v_s_139_);
v_val_142_ = lean_ctor_get(v___x_140_, 0);
lean_inc(v_val_142_);
lean_dec_ref_known(v___x_140_, 1);
return v_val_142_;
}
}
}
LEAN_EXPORT uint8_t l_String_Slice_isInt(lean_object* v_s_143_){
_start:
{
lean_object* v_str_144_; lean_object* v_startInclusive_145_; lean_object* v_endExclusive_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v_decide_149_; 
v_str_144_ = lean_ctor_get(v_s_143_, 0);
v_startInclusive_145_ = lean_ctor_get(v_s_143_, 1);
v_endExclusive_146_ = lean_ctor_get(v_s_143_, 2);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = lean_nat_sub(v_endExclusive_146_, v_startInclusive_145_);
v_decide_149_ = lean_nat_dec_eq(v___x_147_, v___x_148_);
lean_dec(v___x_148_);
if (v_decide_149_ == 0)
{
uint32_t v___x_150_; uint32_t v___x_151_; uint8_t v___x_152_; 
v___x_150_ = 45;
v___x_151_ = lean_string_utf8_get_fast(v_str_144_, v_startInclusive_145_);
v___x_152_ = lean_uint32_dec_eq(v___x_151_, v___x_150_);
if (v___x_152_ == 0)
{
uint8_t v___x_153_; 
v___x_153_ = l_String_Slice_isNat(v_s_143_);
lean_dec_ref(v_s_143_);
return v___x_153_;
}
else
{
lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_164_; 
lean_inc(v_endExclusive_146_);
lean_inc(v_startInclusive_145_);
lean_inc_ref(v_str_144_);
v_isSharedCheck_164_ = !lean_is_exclusive(v_s_143_);
if (v_isSharedCheck_164_ == 0)
{
lean_object* v_unused_165_; lean_object* v_unused_166_; lean_object* v_unused_167_; 
v_unused_165_ = lean_ctor_get(v_s_143_, 2);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_s_143_, 1);
lean_dec(v_unused_166_);
v_unused_167_ = lean_ctor_get(v_s_143_, 0);
lean_dec(v_unused_167_);
v___x_155_ = v_s_143_;
v_isShared_156_ = v_isSharedCheck_164_;
goto v_resetjp_154_;
}
else
{
lean_dec(v_s_143_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_164_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_161_; 
v___x_157_ = lean_string_utf8_next_fast(v_str_144_, v_startInclusive_145_);
v___x_158_ = lean_nat_sub(v___x_157_, v_startInclusive_145_);
v___x_159_ = lean_nat_add(v_startInclusive_145_, v___x_158_);
lean_dec(v___x_158_);
lean_dec(v_startInclusive_145_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 1, v___x_159_);
v___x_161_ = v___x_155_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_str_144_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_163_, 2, v_endExclusive_146_);
v___x_161_ = v_reuseFailAlloc_163_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
uint8_t v___x_162_; 
v___x_162_ = l_String_Slice_isNat(v___x_161_);
lean_dec_ref(v___x_161_);
return v___x_162_;
}
}
}
}
else
{
uint8_t v___x_168_; 
v___x_168_ = l_String_Slice_isNat(v_s_143_);
lean_dec_ref(v_s_143_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_isInt___boxed(lean_object* v_s_169_){
_start:
{
uint8_t v_res_170_; lean_object* v_r_171_; 
v_res_170_ = l_String_Slice_isInt(v_s_169_);
v_r_171_ = lean_box(v_res_170_);
return v_r_171_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_toInt_x3f(lean_object* v_s_172_){
_start:
{
lean_object* v_str_185_; lean_object* v_startInclusive_186_; lean_object* v_endExclusive_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v_decide_190_; 
v_str_185_ = lean_ctor_get(v_s_172_, 0);
v_startInclusive_186_ = lean_ctor_get(v_s_172_, 1);
v_endExclusive_187_ = lean_ctor_get(v_s_172_, 2);
v___x_188_ = lean_unsigned_to_nat(0u);
v___x_189_ = lean_nat_sub(v_endExclusive_187_, v_startInclusive_186_);
v_decide_190_ = lean_nat_dec_eq(v___x_188_, v___x_189_);
lean_dec(v___x_189_);
if (v_decide_190_ == 0)
{
uint32_t v___x_191_; uint32_t v___x_192_; uint8_t v___x_193_; 
v___x_191_ = 45;
v___x_192_ = lean_string_utf8_get_fast(v_str_185_, v_startInclusive_186_);
v___x_193_ = lean_uint32_dec_eq(v___x_192_, v___x_191_);
if (v___x_193_ == 0)
{
goto v___jp_173_;
}
else
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_214_; 
lean_inc(v_endExclusive_187_);
lean_inc(v_startInclusive_186_);
lean_inc_ref(v_str_185_);
v_isSharedCheck_214_ = !lean_is_exclusive(v_s_172_);
if (v_isSharedCheck_214_ == 0)
{
lean_object* v_unused_215_; lean_object* v_unused_216_; lean_object* v_unused_217_; 
v_unused_215_ = lean_ctor_get(v_s_172_, 2);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_s_172_, 1);
lean_dec(v_unused_216_);
v_unused_217_ = lean_ctor_get(v_s_172_, 0);
lean_dec(v_unused_217_);
v___x_195_ = v_s_172_;
v_isShared_196_ = v_isSharedCheck_214_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_s_172_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_214_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_201_; 
v___x_197_ = lean_string_utf8_next_fast(v_str_185_, v_startInclusive_186_);
v___x_198_ = lean_nat_sub(v___x_197_, v_startInclusive_186_);
v___x_199_ = lean_nat_add(v_startInclusive_186_, v___x_198_);
lean_dec(v___x_198_);
lean_dec(v_startInclusive_186_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v___x_199_);
v___x_201_ = v___x_195_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v_str_185_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v___x_199_);
lean_ctor_set(v_reuseFailAlloc_213_, 2, v_endExclusive_187_);
v___x_201_ = v_reuseFailAlloc_213_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_202_; 
v___x_202_ = lean_string_slice_to_nat(v___x_201_);
if (lean_obj_tag(v___x_202_) == 0)
{
lean_object* v___x_203_; 
v___x_203_ = lean_box(0);
return v___x_203_;
}
else
{
lean_object* v_val_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_212_; 
v_val_204_ = lean_ctor_get(v___x_202_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_202_);
if (v_isSharedCheck_212_ == 0)
{
v___x_206_ = v___x_202_;
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_val_204_);
lean_dec(v___x_202_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_212_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v___x_210_; 
v___x_208_ = l_Int_negOfNat(v_val_204_);
lean_dec(v_val_204_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 0, v___x_208_);
v___x_210_ = v___x_206_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_208_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
}
}
}
}
else
{
goto v___jp_173_;
}
v___jp_173_:
{
lean_object* v___x_174_; 
v___x_174_ = lean_string_slice_to_nat(v_s_172_);
if (lean_obj_tag(v___x_174_) == 0)
{
lean_object* v___x_175_; 
v___x_175_ = lean_box(0);
return v___x_175_;
}
else
{
lean_object* v_val_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_184_; 
v_val_176_ = lean_ctor_get(v___x_174_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_184_ == 0)
{
v___x_178_ = v___x_174_;
v_isShared_179_ = v_isSharedCheck_184_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_val_176_);
lean_dec(v___x_174_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_184_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v___x_180_; lean_object* v___x_182_; 
v___x_180_ = lean_nat_to_int(v_val_176_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v___x_180_);
v___x_182_ = v___x_178_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_180_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_toInt_x21(lean_object* v_s_219_){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = l_String_Slice_toInt_x3f(v_s_219_);
if (lean_obj_tag(v___x_220_) == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = l_Int_instInhabited;
v___x_222_ = ((lean_object*)(l_String_Slice_toInt_x21___closed__0));
v___x_223_ = l_panic___redArg(v___x_221_, v___x_222_);
return v___x_223_;
}
else
{
lean_object* v_val_224_; 
v_val_224_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_224_);
lean_dec_ref_known(v___x_220_, 1);
return v_val_224_;
}
}
}
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Slice_Numeric(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Slice_Numeric(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Slice_Numeric(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Slice_Numeric(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Slice_Numeric(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Slice_Numeric(builtin);
}
#ifdef __cplusplus
}
#endif
