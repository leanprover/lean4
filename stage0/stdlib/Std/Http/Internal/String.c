// Lean compiler output
// Module: Std.Http.Internal.String
// Imports: import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred import Init.Grind public import Init.Data.String.TakeDrop public import Std.Http.Internal.Char import Init.Data.String.Csimp import Init.Data.String.Lemmas.Search import Init.Data.ByteArray.Lemmas import Init.Data.Array.Lemmas import Init.Data.List.ToArray import Init.Data.UInt.Lemmas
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_String_toListImpl(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Internal_quoteCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Http_Internal_quoteCore___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_quoteCore___redArg___closed__0_value;
static const lean_string_object l_Std_Http_Internal_quoteCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\\"};
static const lean_object* l_Std_Http_Internal_quoteCore___redArg___closed__1 = (const lean_object*)&l_Std_Http_Internal_quoteCore___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore___redArg(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Http_Internal_quoteHttpString_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Http_Internal_quoteHttpString_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Internal_quoteHttpString_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Internal_quoteHttpString_spec__1___boxed(lean_object*);
static const lean_string_object l_Std_Http_Internal_quoteHttpString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l_Std_Http_Internal_quoteHttpString___redArg___closed__0 = (const lean_object*)&l_Std_Http_Internal_quoteHttpString___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Internal_quoteHttpString_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Internal_quoteHttpString_x3f_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_Internal_quoteHttpString_x21_spec__0(lean_object*);
static const lean_string_object l_Std_Http_Internal_quoteHttpString_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Std.Http.Internal.String"};
static const lean_object* l_Std_Http_Internal_quoteHttpString_x21___closed__0 = (const lean_object*)&l_Std_Http_Internal_quoteHttpString_x21___closed__0_value;
static const lean_string_object l_Std_Http_Internal_quoteHttpString_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Http.Internal.quoteHttpString!"};
static const lean_object* l_Std_Http_Internal_quoteHttpString_x21___closed__1 = (const lean_object*)&l_Std_Http_Internal_quoteHttpString_x21___closed__1_value;
static const lean_string_object l_Std_Http_Internal_quoteHttpString_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "invalid HTTP quoted-string content"};
static const lean_object* l_Std_Http_Internal_quoteHttpString_x21___closed__2 = (const lean_object*)&l_Std_Http_Internal_quoteHttpString_x21___closed__2_value;
static lean_once_cell_t l_Std_Http_Internal_quoteHttpString_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Internal_quoteHttpString_x21___closed__3;
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString_x21(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_start_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_start_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_valid_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_valid_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_done_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_done_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_invalid_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_invalid_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_unquoteHttpString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1(lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_isTokenImpl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_isTokenImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_isFieldValueImpl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_isFieldValueImpl_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_isFieldValueImpl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_isFieldValueImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_ofAsciiBytes___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_ofAsciiBytes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore___redArg(uint32_t v_c_3_){
_start:
{
uint32_t v___x_22_; uint8_t v___x_23_; 
v___x_22_ = 9;
v___x_23_ = lean_uint32_dec_eq(v_c_3_, v___x_22_);
if (v___x_23_ == 0)
{
uint32_t v___x_24_; uint8_t v___x_25_; 
v___x_24_ = 32;
v___x_25_ = lean_uint32_dec_eq(v_c_3_, v___x_24_);
if (v___x_25_ == 0)
{
uint32_t v___x_26_; uint8_t v___x_27_; 
v___x_26_ = 33;
v___x_27_ = lean_uint32_dec_eq(v_c_3_, v___x_26_);
if (v___x_27_ == 0)
{
uint32_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 35;
v___x_29_ = lean_uint32_dec_le(v___x_28_, v_c_3_);
if (v___x_29_ == 0)
{
goto v___jp_17_;
}
else
{
uint32_t v___x_30_; uint8_t v___x_31_; 
v___x_30_ = 91;
v___x_31_ = lean_uint32_dec_le(v_c_3_, v___x_30_);
if (v___x_31_ == 0)
{
goto v___jp_17_;
}
else
{
goto v___jp_4_;
}
}
}
else
{
goto v___jp_4_;
}
}
else
{
goto v___jp_4_;
}
}
else
{
goto v___jp_4_;
}
v___jp_4_:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l_Std_Http_Internal_quoteCore___redArg___closed__0));
v___x_6_ = lean_string_push(v___x_5_, v_c_3_);
return v___x_6_;
}
v___jp_7_:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_8_ = ((lean_object*)(l_Std_Http_Internal_quoteCore___redArg___closed__1));
v___x_9_ = ((lean_object*)(l_Std_Http_Internal_quoteCore___redArg___closed__0));
v___x_10_ = lean_string_push(v___x_9_, v_c_3_);
v___x_11_ = lean_string_append(v___x_8_, v___x_10_);
lean_dec_ref(v___x_10_);
return v___x_11_;
}
v___jp_12_:
{
uint32_t v___x_13_; uint8_t v___x_14_; 
v___x_13_ = 34;
v___x_14_ = lean_uint32_dec_eq(v_c_3_, v___x_13_);
if (v___x_14_ == 0)
{
uint32_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = 92;
v___x_16_ = lean_uint32_dec_eq(v_c_3_, v___x_15_);
goto v___jp_7_;
}
else
{
goto v___jp_7_;
}
}
v___jp_17_:
{
uint32_t v___x_18_; uint8_t v___x_19_; 
v___x_18_ = 93;
v___x_19_ = lean_uint32_dec_le(v___x_18_, v_c_3_);
if (v___x_19_ == 0)
{
goto v___jp_12_;
}
else
{
uint32_t v___x_20_; uint8_t v___x_21_; 
v___x_20_ = 126;
v___x_21_ = lean_uint32_dec_le(v_c_3_, v___x_20_);
if (v___x_21_ == 0)
{
goto v___jp_12_;
}
else
{
goto v___jp_4_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore___redArg___boxed(lean_object* v_c_32_){
_start:
{
uint32_t v_c_boxed_33_; lean_object* v_res_34_; 
v_c_boxed_33_ = lean_unbox_uint32(v_c_32_);
lean_dec(v_c_32_);
v_res_34_ = l_Std_Http_Internal_quoteCore___redArg(v_c_boxed_33_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore(uint32_t v_c_35_, lean_object* v_h_u2080_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Std_Http_Internal_quoteCore___redArg(v_c_35_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteCore___boxed(lean_object* v_c_38_, lean_object* v_h_u2080_39_){
_start:
{
uint32_t v_c_boxed_40_; lean_object* v_res_41_; 
v_c_boxed_40_ = lean_unbox_uint32(v_c_38_);
lean_dec(v_c_38_);
v_res_41_ = l_Std_Http_Internal_quoteCore(v_c_boxed_40_, v_h_u2080_39_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Http_Internal_quoteHttpString_spec__0(lean_object* v_x_42_, lean_object* v_x_43_){
_start:
{
if (!lean_is_scalar(v_x_43_))
{
lean_object* v_head_44_; lean_object* v_tail_45_; uint32_t v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v_head_44_ = lean_ctor_get(v_x_43_, 0);
v_tail_45_ = lean_ctor_get(v_x_43_, 1);
v___x_46_ = lean_unbox_uint32(v_head_44_);
v___x_47_ = l_Std_Http_Internal_quoteCore___redArg(v___x_46_);
v___x_48_ = lean_string_append(v_x_42_, v___x_47_);
lean_dec_ref(v___x_47_);
v_x_42_ = v___x_48_;
v_x_43_ = v_tail_45_;
goto _start;
}
else
{
return v_x_42_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Http_Internal_quoteHttpString_spec__0___boxed(lean_object* v_x_50_, lean_object* v_x_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_List_foldl___at___00Std_Http_Internal_quoteHttpString_spec__0(v_x_50_, v_x_51_);
lean_dec(v_x_51_);
return v_res_52_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Internal_quoteHttpString_spec__1(lean_object* v_x_53_){
_start:
{
if (!lean_is_scalar(v_x_53_))
{
lean_object* v_head_55_; lean_object* v_tail_56_; uint32_t v___x_73_; uint32_t v___x_74_; uint8_t v___x_75_; 
v_head_55_ = lean_ctor_get(v_x_53_, 0);
v_tail_56_ = lean_ctor_get(v_x_53_, 1);
v___x_73_ = 33;
v___x_74_ = lean_unbox_uint32(v_head_55_);
v___x_75_ = lean_uint32_dec_eq(v___x_74_, v___x_73_);
if (v___x_75_ == 0)
{
uint32_t v___x_76_; uint32_t v___x_77_; uint8_t v___x_78_; 
v___x_76_ = 35;
v___x_77_ = lean_unbox_uint32(v_head_55_);
v___x_78_ = lean_uint32_dec_eq(v___x_77_, v___x_76_);
if (v___x_78_ == 0)
{
uint32_t v___x_79_; uint32_t v___x_80_; uint8_t v___x_81_; 
v___x_79_ = 36;
v___x_80_ = lean_unbox_uint32(v_head_55_);
v___x_81_ = lean_uint32_dec_eq(v___x_80_, v___x_79_);
if (v___x_81_ == 0)
{
uint32_t v___x_82_; uint32_t v___x_83_; uint8_t v___x_84_; 
v___x_82_ = 37;
v___x_83_ = lean_unbox_uint32(v_head_55_);
v___x_84_ = lean_uint32_dec_eq(v___x_83_, v___x_82_);
if (v___x_84_ == 0)
{
uint32_t v___x_85_; uint32_t v___x_86_; uint8_t v___x_87_; 
v___x_85_ = 38;
v___x_86_ = lean_unbox_uint32(v_head_55_);
v___x_87_ = lean_uint32_dec_eq(v___x_86_, v___x_85_);
if (v___x_87_ == 0)
{
uint32_t v___x_88_; uint32_t v___x_89_; uint8_t v___x_90_; 
v___x_88_ = 39;
v___x_89_ = lean_unbox_uint32(v_head_55_);
v___x_90_ = lean_uint32_dec_eq(v___x_89_, v___x_88_);
if (v___x_90_ == 0)
{
uint32_t v___x_91_; uint32_t v___x_92_; uint8_t v___x_93_; 
v___x_91_ = 42;
v___x_92_ = lean_unbox_uint32(v_head_55_);
v___x_93_ = lean_uint32_dec_eq(v___x_92_, v___x_91_);
if (v___x_93_ == 0)
{
uint32_t v___x_94_; uint32_t v___x_95_; uint8_t v___x_96_; 
v___x_94_ = 43;
v___x_95_ = lean_unbox_uint32(v_head_55_);
v___x_96_ = lean_uint32_dec_eq(v___x_95_, v___x_94_);
if (v___x_96_ == 0)
{
uint32_t v___x_97_; uint32_t v___x_98_; uint8_t v___x_99_; 
v___x_97_ = 45;
v___x_98_ = lean_unbox_uint32(v_head_55_);
v___x_99_ = lean_uint32_dec_eq(v___x_98_, v___x_97_);
if (v___x_99_ == 0)
{
uint32_t v___x_100_; uint32_t v___x_101_; uint8_t v___x_102_; 
v___x_100_ = 46;
v___x_101_ = lean_unbox_uint32(v_head_55_);
v___x_102_ = lean_uint32_dec_eq(v___x_101_, v___x_100_);
if (v___x_102_ == 0)
{
uint32_t v___x_103_; uint32_t v___x_104_; uint8_t v___x_105_; 
v___x_103_ = 94;
v___x_104_ = lean_unbox_uint32(v_head_55_);
v___x_105_ = lean_uint32_dec_eq(v___x_104_, v___x_103_);
if (v___x_105_ == 0)
{
uint32_t v___x_106_; uint32_t v___x_107_; uint8_t v___x_108_; 
v___x_106_ = 95;
v___x_107_ = lean_unbox_uint32(v_head_55_);
v___x_108_ = lean_uint32_dec_eq(v___x_107_, v___x_106_);
if (v___x_108_ == 0)
{
uint32_t v___x_109_; uint32_t v___x_110_; uint8_t v___x_111_; 
v___x_109_ = 96;
v___x_110_ = lean_unbox_uint32(v_head_55_);
v___x_111_ = lean_uint32_dec_eq(v___x_110_, v___x_109_);
if (v___x_111_ == 0)
{
uint32_t v___x_112_; uint32_t v___x_113_; uint8_t v___x_114_; 
v___x_112_ = 124;
v___x_113_ = lean_unbox_uint32(v_head_55_);
v___x_114_ = lean_uint32_dec_eq(v___x_113_, v___x_112_);
if (v___x_114_ == 0)
{
uint32_t v___x_115_; uint32_t v___x_116_; uint8_t v___x_117_; 
v___x_115_ = 126;
v___x_116_ = lean_unbox_uint32(v_head_55_);
v___x_117_ = lean_uint32_dec_eq(v___x_116_, v___x_115_);
if (v___x_117_ == 0)
{
uint32_t v___x_118_; uint32_t v___x_119_; uint8_t v___x_120_; 
v___x_118_ = 48;
v___x_119_ = lean_unbox_uint32(v_head_55_);
v___x_120_ = lean_uint32_dec_le(v___x_118_, v___x_119_);
if (v___x_120_ == 0)
{
goto v___jp_65_;
}
else
{
uint32_t v___x_121_; uint32_t v___x_122_; uint8_t v___x_123_; 
v___x_121_ = 57;
v___x_122_ = lean_unbox_uint32(v_head_55_);
v___x_123_ = lean_uint32_dec_le(v___x_122_, v___x_121_);
if (v___x_123_ == 0)
{
goto v___jp_65_;
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
v___jp_57_:
{
uint32_t v___x_58_; uint32_t v___x_59_; uint8_t v___x_60_; 
v___x_58_ = 97;
v___x_59_ = lean_unbox_uint32(v_head_55_);
v___x_60_ = lean_uint32_dec_le(v___x_58_, v___x_59_);
if (v___x_60_ == 0)
{
return v___x_60_;
}
else
{
uint32_t v___x_61_; uint32_t v___x_62_; uint8_t v___x_63_; 
v___x_61_ = 122;
v___x_62_ = lean_unbox_uint32(v_head_55_);
v___x_63_ = lean_uint32_dec_le(v___x_62_, v___x_61_);
if (v___x_63_ == 0)
{
return v___x_63_;
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
}
v___jp_65_:
{
uint32_t v___x_66_; uint32_t v___x_67_; uint8_t v___x_68_; 
v___x_66_ = 65;
v___x_67_ = lean_unbox_uint32(v_head_55_);
v___x_68_ = lean_uint32_dec_le(v___x_66_, v___x_67_);
if (v___x_68_ == 0)
{
goto v___jp_57_;
}
else
{
uint32_t v___x_69_; uint32_t v___x_70_; uint8_t v___x_71_; 
v___x_69_ = 90;
v___x_70_ = lean_unbox_uint32(v_head_55_);
v___x_71_ = lean_uint32_dec_le(v___x_70_, v___x_69_);
if (v___x_71_ == 0)
{
goto v___jp_57_;
}
else
{
v_x_53_ = v_tail_56_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_54_; 
v___x_54_ = 1;
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Internal_quoteHttpString_spec__1___boxed(lean_object* v_x_140_){
_start:
{
uint8_t v_res_141_; lean_object* v_r_142_; 
v_res_141_ = l_List_all___at___00Std_Http_Internal_quoteHttpString_spec__1(v_x_140_);
lean_dec(v_x_140_);
v_r_142_ = lean_box(v_res_141_);
return v_r_142_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString___redArg(lean_object* v_s_144_){
_start:
{
lean_object* v_sl_145_; uint8_t v___x_150_; 
lean_inc_ref(v_s_144_);
v_sl_145_ = l_String_toListImpl(v_s_144_);
v___x_150_ = l_List_all___at___00Std_Http_Internal_quoteHttpString_spec__1(v_sl_145_);
if (v___x_150_ == 0)
{
lean_dec_ref(v_s_144_);
goto v___jp_146_;
}
else
{
uint8_t v___x_151_; 
v___x_151_ = l_List_isEmpty___redArg(v_sl_145_);
if (v___x_151_ == 0)
{
lean_dec(v_sl_145_);
return v_s_144_;
}
else
{
lean_dec_ref(v_s_144_);
goto v___jp_146_;
}
}
v___jp_146_:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_147_ = ((lean_object*)(l_Std_Http_Internal_quoteHttpString___redArg___closed__0));
v___x_148_ = l_List_foldl___at___00Std_Http_Internal_quoteHttpString_spec__0(v___x_147_, v_sl_145_);
lean_dec(v_sl_145_);
v___x_149_ = lean_string_append(v___x_148_, v___x_147_);
return v___x_149_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString(lean_object* v_s_152_, lean_object* v_h_153_){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = l_Std_Http_Internal_quoteHttpString___redArg(v_s_152_);
return v___x_154_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Std_Http_Internal_quoteHttpString_x3f_spec__0(lean_object* v_x_155_){
_start:
{
if (!lean_is_scalar(v_x_155_))
{
lean_object* v_head_157_; lean_object* v_tail_158_; uint32_t v___x_183_; uint32_t v___x_184_; uint8_t v___x_185_; 
v_head_157_ = lean_ctor_get(v_x_155_, 0);
v_tail_158_ = lean_ctor_get(v_x_155_, 1);
v___x_183_ = 9;
v___x_184_ = lean_unbox_uint32(v_head_157_);
v___x_185_ = lean_uint32_dec_eq(v___x_184_, v___x_183_);
if (v___x_185_ == 0)
{
uint32_t v___x_186_; uint32_t v___x_187_; uint8_t v___x_188_; 
v___x_186_ = 32;
v___x_187_ = lean_unbox_uint32(v_head_157_);
v___x_188_ = lean_uint32_dec_eq(v___x_187_, v___x_186_);
if (v___x_188_ == 0)
{
uint32_t v___x_189_; uint32_t v___x_190_; uint8_t v___x_191_; 
v___x_189_ = 33;
v___x_190_ = lean_unbox_uint32(v_head_157_);
v___x_191_ = lean_uint32_dec_eq(v___x_190_, v___x_189_);
if (v___x_191_ == 0)
{
uint32_t v___x_192_; uint32_t v___x_193_; uint8_t v___x_194_; 
v___x_192_ = 35;
v___x_193_ = lean_unbox_uint32(v_head_157_);
v___x_194_ = lean_uint32_dec_le(v___x_192_, v___x_193_);
if (v___x_194_ == 0)
{
goto v___jp_175_;
}
else
{
uint32_t v___x_195_; uint32_t v___x_196_; uint8_t v___x_197_; 
v___x_195_ = 91;
v___x_196_ = lean_unbox_uint32(v_head_157_);
v___x_197_ = lean_uint32_dec_le(v___x_196_, v___x_195_);
if (v___x_197_ == 0)
{
goto v___jp_175_;
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
v___jp_159_:
{
uint32_t v___x_160_; uint32_t v___x_161_; uint8_t v___x_162_; 
v___x_160_ = 9;
v___x_161_ = lean_unbox_uint32(v_head_157_);
v___x_162_ = lean_uint32_dec_eq(v___x_161_, v___x_160_);
if (v___x_162_ == 0)
{
uint32_t v___x_163_; uint32_t v___x_164_; uint8_t v___x_165_; 
v___x_163_ = 32;
v___x_164_ = lean_unbox_uint32(v_head_157_);
v___x_165_ = lean_uint32_dec_eq(v___x_164_, v___x_163_);
if (v___x_165_ == 0)
{
uint32_t v___x_166_; uint32_t v___x_167_; uint8_t v___x_168_; 
v___x_166_ = 33;
v___x_167_ = lean_unbox_uint32(v_head_157_);
v___x_168_ = lean_uint32_dec_le(v___x_166_, v___x_167_);
if (v___x_168_ == 0)
{
return v___x_168_;
}
else
{
uint32_t v___x_169_; uint32_t v___x_170_; uint8_t v___x_171_; 
v___x_169_ = 126;
v___x_170_ = lean_unbox_uint32(v_head_157_);
v___x_171_ = lean_uint32_dec_le(v___x_170_, v___x_169_);
if (v___x_171_ == 0)
{
return v___x_171_;
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
v___jp_175_:
{
uint32_t v___x_176_; uint32_t v___x_177_; uint8_t v___x_178_; 
v___x_176_ = 93;
v___x_177_ = lean_unbox_uint32(v_head_157_);
v___x_178_ = lean_uint32_dec_le(v___x_176_, v___x_177_);
if (v___x_178_ == 0)
{
goto v___jp_159_;
}
else
{
uint32_t v___x_179_; uint32_t v___x_180_; uint8_t v___x_181_; 
v___x_179_ = 126;
v___x_180_ = lean_unbox_uint32(v_head_157_);
v___x_181_ = lean_uint32_dec_le(v___x_180_, v___x_179_);
if (v___x_181_ == 0)
{
goto v___jp_159_;
}
else
{
v_x_155_ = v_tail_158_;
goto _start;
}
}
}
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 1;
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Std_Http_Internal_quoteHttpString_x3f_spec__0___boxed(lean_object* v_x_202_){
_start:
{
uint8_t v_res_203_; lean_object* v_r_204_; 
v_res_203_ = l_List_all___at___00Std_Http_Internal_quoteHttpString_x3f_spec__0(v_x_202_);
lean_dec(v_x_202_);
v_r_204_ = lean_box(v_res_203_);
return v_r_204_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString_x3f(lean_object* v_s_205_){
_start:
{
lean_object* v___x_206_; uint8_t v___x_207_; 
lean_inc_ref(v_s_205_);
v___x_206_ = l_String_toListImpl(v_s_205_);
v___x_207_ = l_List_all___at___00Std_Http_Internal_quoteHttpString_x3f_spec__0(v___x_206_);
lean_dec(v___x_206_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; 
lean_dec_ref(v_s_205_);
v___x_208_ = lean_box(0);
return v___x_208_;
}
else
{
lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_209_ = l_Std_Http_Internal_quoteHttpString___redArg(v_s_205_);
v___x_210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_Http_Internal_quoteHttpString_x21_spec__0(lean_object* v_msg_211_){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = ((lean_object*)(l_Std_Http_Internal_quoteCore___redArg___closed__0));
v___x_213_ = lean_panic_fn_borrowed(v___x_212_, v_msg_211_);
return v___x_213_;
}
}
static lean_object* _init_l_Std_Http_Internal_quoteHttpString_x21___closed__3(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_217_ = ((lean_object*)(l_Std_Http_Internal_quoteHttpString_x21___closed__2));
v___x_218_ = lean_unsigned_to_nat(12u);
v___x_219_ = lean_unsigned_to_nat(90u);
v___x_220_ = ((lean_object*)(l_Std_Http_Internal_quoteHttpString_x21___closed__1));
v___x_221_ = ((lean_object*)(l_Std_Http_Internal_quoteHttpString_x21___closed__0));
v___x_222_ = l_mkPanicMessageWithDecl(v___x_221_, v___x_220_, v___x_219_, v___x_218_, v___x_217_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_quoteHttpString_x21(lean_object* v_s_223_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = l_Std_Http_Internal_quoteHttpString_x3f(v_s_223_);
if (!lean_is_scalar(v___x_224_))
{
lean_object* v_val_227_; 
v_val_227_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v___x_224_, 1);
return v_val_227_;
}
else
{
lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_225_ = lean_obj_once(&l_Std_Http_Internal_quoteHttpString_x21___closed__3, &l_Std_Http_Internal_quoteHttpString_x21___closed__3_once, _init_l_Std_Http_Internal_quoteHttpString_x21___closed__3);
v___x_226_ = l_panic___at___00Std_Http_Internal_quoteHttpString_x21_spec__0(v___x_225_);
return v___x_226_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorIdx___impl(lean_object* v_x_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = lean_obj_tag_nat(v_x_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorIdx___impl___boxed(lean_object* v_x_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorIdx___impl(v_x_230_);
lean_dec(v_x_230_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(lean_object* v_t_232_, lean_object* v_k_233_){
_start:
{
switch(lean_obj_tag(v_t_232_))
{
case 1:
{
uint8_t v_escaped_234_; lean_object* v_acc_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v_escaped_234_ = lean_ctor_get_uint8(v_t_232_, sizeof(void*)*1);
v_acc_235_ = lean_ctor_get(v_t_232_, 0);
lean_inc_ref(v_acc_235_);
lean_dec_ref_known(v_t_232_, 1);
v___x_236_ = lean_box(v_escaped_234_);
v___x_237_ = lean_apply_2(v_k_233_, v___x_236_, v_acc_235_);
return v___x_237_;
}
case 2:
{
lean_object* v_result_238_; lean_object* v___x_239_; 
v_result_238_ = lean_ctor_get(v_t_232_, 0);
lean_inc_ref(v_result_238_);
lean_dec_ref_known(v_t_232_, 1);
v___x_239_ = lean_apply_1(v_k_233_, v_result_238_);
return v___x_239_;
}
default: 
{
lean_dec(v_t_232_);
return v_k_233_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim(lean_object* v_motive_240_, lean_object* v_ctorIdx_241_, lean_object* v_t_242_, lean_object* v_h_243_, lean_object* v_k_244_){
_start:
{
lean_object* v___x_245_; 
v___x_245_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_242_, v_k_244_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___boxed(lean_object* v_motive_246_, lean_object* v_ctorIdx_247_, lean_object* v_t_248_, lean_object* v_h_249_, lean_object* v_k_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim(v_motive_246_, v_ctorIdx_247_, v_t_248_, v_h_249_, v_k_250_);
lean_dec(v_ctorIdx_247_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_start_elim___redArg(lean_object* v_t_252_, lean_object* v_start_253_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_252_, v_start_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_start_elim(lean_object* v_motive_255_, lean_object* v_t_256_, lean_object* v_h_257_, lean_object* v_start_258_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_256_, v_start_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_valid_elim___redArg(lean_object* v_t_260_, lean_object* v_valid_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_260_, v_valid_261_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_valid_elim(lean_object* v_motive_263_, lean_object* v_t_264_, lean_object* v_h_265_, lean_object* v_valid_266_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_264_, v_valid_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_done_elim___redArg(lean_object* v_t_268_, lean_object* v_done_269_){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_268_, v_done_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_done_elim(lean_object* v_motive_271_, lean_object* v_t_272_, lean_object* v_h_273_, lean_object* v_done_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_272_, v_done_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_invalid_elim___redArg(lean_object* v_t_276_, lean_object* v_invalid_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_276_, v_invalid_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_invalid_elim(lean_object* v_motive_279_, lean_object* v_t_280_, lean_object* v_h_281_, lean_object* v_invalid_282_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = l___private_Std_Http_Internal_String_0__Std_Http_Internal_UnquoteState_ctorElim___redArg(v_t_280_, v_invalid_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0(lean_object* v_s_284_, lean_object* v_pos_285_){
_start:
{
lean_object* v_str_286_; lean_object* v_startInclusive_287_; lean_object* v_endExclusive_288_; lean_object* v___x_289_; lean_object* v___x_296_; lean_object* v___x_297_; uint8_t v_decide_298_; 
v_str_286_ = lean_ctor_get(v_s_284_, 0);
v_startInclusive_287_ = lean_ctor_get(v_s_284_, 1);
v_endExclusive_288_ = lean_ctor_get(v_s_284_, 2);
v___x_289_ = lean_nat_add(v_startInclusive_287_, v_pos_285_);
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_nat_sub(v_endExclusive_288_, v___x_289_);
v_decide_298_ = lean_nat_dec_eq(v___x_296_, v___x_297_);
lean_dec(v___x_297_);
if (v_decide_298_ == 0)
{
uint32_t v___x_299_; uint32_t v___x_310_; uint8_t v___x_311_; 
v___x_299_ = lean_string_utf8_get_fast(v_str_286_, v___x_289_);
v___x_310_ = 33;
v___x_311_ = lean_uint32_dec_eq(v___x_299_, v___x_310_);
if (v___x_311_ == 0)
{
uint32_t v___x_312_; uint8_t v___x_313_; 
v___x_312_ = 35;
v___x_313_ = lean_uint32_dec_eq(v___x_299_, v___x_312_);
if (v___x_313_ == 0)
{
uint32_t v___x_314_; uint8_t v___x_315_; 
v___x_314_ = 36;
v___x_315_ = lean_uint32_dec_eq(v___x_299_, v___x_314_);
if (v___x_315_ == 0)
{
uint32_t v___x_316_; uint8_t v___x_317_; 
v___x_316_ = 37;
v___x_317_ = lean_uint32_dec_eq(v___x_299_, v___x_316_);
if (v___x_317_ == 0)
{
uint32_t v___x_318_; uint8_t v___x_319_; 
v___x_318_ = 38;
v___x_319_ = lean_uint32_dec_eq(v___x_299_, v___x_318_);
if (v___x_319_ == 0)
{
uint32_t v___x_320_; uint8_t v___x_321_; 
v___x_320_ = 39;
v___x_321_ = lean_uint32_dec_eq(v___x_299_, v___x_320_);
if (v___x_321_ == 0)
{
uint32_t v___x_322_; uint8_t v___x_323_; 
v___x_322_ = 42;
v___x_323_ = lean_uint32_dec_eq(v___x_299_, v___x_322_);
if (v___x_323_ == 0)
{
uint32_t v___x_324_; uint8_t v___x_325_; 
v___x_324_ = 43;
v___x_325_ = lean_uint32_dec_eq(v___x_299_, v___x_324_);
if (v___x_325_ == 0)
{
uint32_t v___x_326_; uint8_t v___x_327_; 
v___x_326_ = 45;
v___x_327_ = lean_uint32_dec_eq(v___x_299_, v___x_326_);
if (v___x_327_ == 0)
{
uint32_t v___x_328_; uint8_t v___x_329_; 
v___x_328_ = 46;
v___x_329_ = lean_uint32_dec_eq(v___x_299_, v___x_328_);
if (v___x_329_ == 0)
{
uint32_t v___x_330_; uint8_t v___x_331_; 
v___x_330_ = 94;
v___x_331_ = lean_uint32_dec_eq(v___x_299_, v___x_330_);
if (v___x_331_ == 0)
{
uint32_t v___x_332_; uint8_t v___x_333_; 
v___x_332_ = 95;
v___x_333_ = lean_uint32_dec_eq(v___x_299_, v___x_332_);
if (v___x_333_ == 0)
{
uint32_t v___x_334_; uint8_t v___x_335_; 
v___x_334_ = 96;
v___x_335_ = lean_uint32_dec_eq(v___x_299_, v___x_334_);
if (v___x_335_ == 0)
{
uint32_t v___x_336_; uint8_t v___x_337_; 
v___x_336_ = 124;
v___x_337_ = lean_uint32_dec_eq(v___x_299_, v___x_336_);
if (v___x_337_ == 0)
{
uint32_t v___x_338_; uint8_t v___x_339_; 
v___x_338_ = 126;
v___x_339_ = lean_uint32_dec_eq(v___x_299_, v___x_338_);
if (v___x_339_ == 0)
{
uint32_t v___x_340_; uint8_t v___x_341_; 
v___x_340_ = 48;
v___x_341_ = lean_uint32_dec_le(v___x_340_, v___x_299_);
if (v___x_341_ == 0)
{
goto v___jp_305_;
}
else
{
uint32_t v___x_342_; uint8_t v___x_343_; 
v___x_342_ = 57;
v___x_343_ = lean_uint32_dec_le(v___x_299_, v___x_342_);
if (v___x_343_ == 0)
{
goto v___jp_305_;
}
else
{
goto v___jp_290_;
}
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
}
else
{
goto v___jp_290_;
}
v___jp_300_:
{
uint32_t v___x_301_; uint8_t v___x_302_; 
v___x_301_ = 97;
v___x_302_ = lean_uint32_dec_le(v___x_301_, v___x_299_);
if (v___x_302_ == 0)
{
lean_dec(v___x_289_);
return v_pos_285_;
}
else
{
uint32_t v___x_303_; uint8_t v___x_304_; 
v___x_303_ = 122;
v___x_304_ = lean_uint32_dec_le(v___x_299_, v___x_303_);
if (v___x_304_ == 0)
{
lean_dec(v___x_289_);
return v_pos_285_;
}
else
{
goto v___jp_290_;
}
}
}
v___jp_305_:
{
uint32_t v___x_306_; uint8_t v___x_307_; 
v___x_306_ = 65;
v___x_307_ = lean_uint32_dec_le(v___x_306_, v___x_299_);
if (v___x_307_ == 0)
{
goto v___jp_300_;
}
else
{
uint32_t v___x_308_; uint8_t v___x_309_; 
v___x_308_ = 90;
v___x_309_ = lean_uint32_dec_le(v___x_299_, v___x_308_);
if (v___x_309_ == 0)
{
goto v___jp_300_;
}
else
{
goto v___jp_290_;
}
}
}
}
else
{
lean_dec(v___x_289_);
return v_pos_285_;
}
v___jp_290_:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_291_ = lean_string_utf8_next_fast(v_str_286_, v___x_289_);
v___x_292_ = lean_nat_sub(v___x_291_, v___x_289_);
lean_dec(v___x_289_);
v___x_293_ = lean_nat_add(v_pos_285_, v___x_292_);
lean_dec(v___x_292_);
v___x_294_ = lean_nat_dec_lt(v_pos_285_, v___x_293_);
if (v___x_294_ == 0)
{
lean_dec(v___x_293_);
return v_pos_285_;
}
else
{
lean_dec(v_pos_285_);
v_pos_285_ = v___x_293_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0___boxed(lean_object* v_s_344_, lean_object* v_pos_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0(v_s_344_, v_pos_345_);
lean_dec_ref(v_s_344_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg(lean_object* v___x_347_, lean_object* v___x_348_, uint32_t v___x_349_, lean_object* v___x_350_, lean_object* v_s_351_, lean_object* v_a_352_, lean_object* v_b_353_){
_start:
{
uint8_t v_decide_354_; 
v_decide_354_ = lean_nat_dec_eq(v_a_352_, v___x_350_);
if (v_decide_354_ == 0)
{
uint32_t v___x_355_; uint8_t v_decide_356_; uint32_t v___x_357_; lean_object* v___x_358_; 
v___x_355_ = 34;
v_decide_356_ = lean_nat_dec_eq(v___x_347_, v___x_348_);
v___x_357_ = lean_string_utf8_get_fast(v_s_351_, v_a_352_);
v___x_358_ = lean_string_utf8_next_fast(v_s_351_, v_a_352_);
lean_dec(v_a_352_);
switch(lean_obj_tag(v_b_353_))
{
case 0:
{
uint8_t v___x_359_; 
v___x_359_ = lean_uint32_dec_eq(v___x_357_, v___x_355_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; 
v___x_360_ = lean_box(3);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_360_;
goto _start;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = ((lean_object*)(l_Std_Http_Internal_quoteCore___redArg___closed__0));
v___x_363_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_363_, 0, v___x_362_);
lean_ctor_set_uint8(v___x_363_, sizeof(void*)*1, v_decide_356_);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_363_;
goto _start;
}
}
case 1:
{
uint8_t v_escaped_365_; lean_object* v_acc_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_419_; 
v_escaped_365_ = lean_ctor_get_uint8(v_b_353_, sizeof(void*)*1);
v_acc_366_ = lean_ctor_get(v_b_353_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v_b_353_);
if (v_isSharedCheck_419_ == 0)
{
v___x_368_ = v_b_353_;
v_isShared_369_ = v_isSharedCheck_419_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_acc_366_);
lean_dec(v_b_353_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_419_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
if (v_escaped_365_ == 0)
{
uint32_t v___x_376_; uint8_t v___x_377_; 
lean_del_object(v___x_368_);
v___x_376_ = 92;
v___x_377_ = lean_uint32_dec_eq(v___x_357_, v___x_376_);
if (v___x_377_ == 0)
{
uint8_t v___x_378_; 
v___x_378_ = lean_uint32_dec_eq(v___x_357_, v___x_355_);
if (v___x_378_ == 0)
{
uint32_t v___x_392_; uint8_t v___x_393_; 
v___x_392_ = 9;
v___x_393_ = lean_uint32_dec_eq(v___x_357_, v___x_392_);
if (v___x_393_ == 0)
{
uint32_t v___x_394_; uint8_t v___x_395_; 
v___x_394_ = 32;
v___x_395_ = lean_uint32_dec_eq(v___x_357_, v___x_394_);
if (v___x_395_ == 0)
{
uint32_t v___x_396_; uint8_t v___x_397_; 
v___x_396_ = 33;
v___x_397_ = lean_uint32_dec_eq(v___x_357_, v___x_396_);
if (v___x_397_ == 0)
{
uint32_t v___x_398_; uint8_t v___x_399_; 
v___x_398_ = 35;
v___x_399_ = lean_uint32_dec_le(v___x_398_, v___x_357_);
if (v___x_399_ == 0)
{
goto v___jp_383_;
}
else
{
uint32_t v___x_400_; uint8_t v___x_401_; 
v___x_400_ = 91;
v___x_401_ = lean_uint32_dec_le(v___x_357_, v___x_400_);
if (v___x_401_ == 0)
{
goto v___jp_383_;
}
else
{
goto v___jp_379_;
}
}
}
else
{
goto v___jp_379_;
}
}
else
{
goto v___jp_379_;
}
}
else
{
goto v___jp_379_;
}
}
else
{
lean_object* v___x_402_; 
v___x_402_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_402_, 0, v_acc_366_);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_402_;
goto _start;
}
v___jp_379_:
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = lean_string_push(v_acc_366_, v___x_357_);
v___x_381_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set_uint8(v___x_381_, sizeof(void*)*1, v___x_378_);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_381_;
goto _start;
}
v___jp_383_:
{
uint32_t v___x_384_; uint8_t v___x_385_; 
v___x_384_ = 93;
v___x_385_ = lean_uint32_dec_le(v___x_384_, v___x_357_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
lean_dec_ref(v_acc_366_);
v___x_386_ = lean_box(3);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_386_;
goto _start;
}
else
{
uint32_t v___x_388_; uint8_t v___x_389_; 
v___x_388_ = 126;
v___x_389_ = lean_uint32_dec_le(v___x_357_, v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; 
lean_dec_ref(v_acc_366_);
v___x_390_ = lean_box(3);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_390_;
goto _start;
}
else
{
goto v___jp_379_;
}
}
}
}
else
{
uint8_t v___x_404_; lean_object* v___x_405_; 
v___x_404_ = lean_uint32_dec_eq(v___x_349_, v___x_355_);
v___x_405_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_405_, 0, v_acc_366_);
lean_ctor_set_uint8(v___x_405_, sizeof(void*)*1, v___x_404_);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_405_;
goto _start;
}
}
else
{
uint32_t v___x_407_; uint8_t v___x_408_; 
v___x_407_ = 9;
v___x_408_ = lean_uint32_dec_eq(v___x_357_, v___x_407_);
if (v___x_408_ == 0)
{
uint32_t v___x_409_; uint8_t v___x_410_; 
v___x_409_ = 32;
v___x_410_ = lean_uint32_dec_eq(v___x_357_, v___x_409_);
if (v___x_410_ == 0)
{
uint32_t v___x_411_; uint8_t v___x_412_; 
v___x_411_ = 33;
v___x_412_ = lean_uint32_dec_le(v___x_411_, v___x_357_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; 
lean_del_object(v___x_368_);
lean_dec_ref(v_acc_366_);
v___x_413_ = lean_box(3);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_413_;
goto _start;
}
else
{
uint32_t v___x_415_; uint8_t v___x_416_; 
v___x_415_ = 126;
v___x_416_ = lean_uint32_dec_le(v___x_357_, v___x_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; 
lean_del_object(v___x_368_);
lean_dec_ref(v_acc_366_);
v___x_417_ = lean_box(3);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_417_;
goto _start;
}
else
{
goto v___jp_370_;
}
}
}
else
{
goto v___jp_370_;
}
}
else
{
goto v___jp_370_;
}
}
v___jp_370_:
{
lean_object* v___x_371_; lean_object* v___x_373_; 
v___x_371_ = lean_string_push(v_acc_366_, v___x_357_);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 0, v___x_371_);
v___x_373_ = v___x_368_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_371_);
v___x_373_ = v_reuseFailAlloc_375_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
lean_ctor_set_uint8(v___x_373_, sizeof(void*)*1, v_decide_356_);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_373_;
goto _start;
}
}
}
}
case 2:
{
lean_object* v___x_420_; 
lean_dec_ref_known(v_b_353_, 1);
v___x_420_ = lean_box(3);
v_a_352_ = v___x_358_;
v_b_353_ = v___x_420_;
goto _start;
}
case 3:
{
v_a_352_ = v___x_358_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_a_352_);
return v_b_353_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg___boxed(lean_object* v___x_423_, lean_object* v___x_424_, lean_object* v___x_425_, lean_object* v___x_426_, lean_object* v_s_427_, lean_object* v_a_428_, lean_object* v_b_429_){
_start:
{
uint32_t v___x_2481__boxed_430_; lean_object* v_res_431_; 
v___x_2481__boxed_430_ = lean_unbox_uint32(v___x_425_);
lean_dec(v___x_425_);
v_res_431_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg(v___x_423_, v___x_424_, v___x_2481__boxed_430_, v___x_426_, v_s_427_, v_a_428_, v_b_429_);
lean_dec_ref(v_s_427_);
lean_dec(v___x_426_);
lean_dec(v___x_424_);
lean_dec(v___x_423_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_unquoteHttpString_x3f(lean_object* v_s_432_){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v_decide_443_; 
v___x_441_ = lean_unsigned_to_nat(0u);
v___x_442_ = lean_string_utf8_byte_size(v_s_432_);
v_decide_443_ = lean_nat_dec_eq(v___x_441_, v___x_442_);
if (v_decide_443_ == 0)
{
uint32_t v___x_444_; uint32_t v___x_445_; uint8_t v___x_446_; 
v___x_444_ = 34;
v___x_445_ = lean_string_utf8_get_fast(v_s_432_, v___x_441_);
v___x_446_ = lean_uint32_dec_eq(v___x_445_, v___x_444_);
if (v___x_446_ == 0)
{
goto v___jp_433_;
}
else
{
lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_447_ = lean_box(0);
v___x_448_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg(v___x_441_, v___x_442_, v___x_445_, v___x_442_, v_s_432_, v___x_441_, v___x_447_);
lean_dec_ref(v_s_432_);
if (lean_obj_tag(v___x_448_) == 2)
{
lean_object* v_result_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_456_; 
v_result_449_ = lean_ctor_get(v___x_448_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_456_ == 0)
{
v___x_451_ = v___x_448_;
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_result_449_);
lean_dec(v___x_448_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_454_; 
if (v_isShared_452_ == 0)
{
lean_ctor_set_tag(v___x_451_, 1);
v___x_454_ = v___x_451_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_result_449_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
else
{
lean_object* v___x_457_; 
lean_dec(v___x_448_);
v___x_457_ = lean_box(0);
return v___x_457_;
}
}
}
else
{
goto v___jp_433_;
}
v___jp_433_:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v_decide_438_; 
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = lean_string_utf8_byte_size(v_s_432_);
lean_inc_ref(v_s_432_);
v___x_436_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_436_, 0, v_s_432_);
lean_ctor_set(v___x_436_, 1, v___x_434_);
lean_ctor_set(v___x_436_, 2, v___x_435_);
v___x_437_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0(v___x_436_, v___x_434_);
lean_dec_ref_known(v___x_436_, 3);
v_decide_438_ = lean_nat_dec_eq(v___x_437_, v___x_435_);
lean_dec(v___x_437_);
if (v_decide_438_ == 0)
{
lean_object* v___x_439_; 
lean_dec_ref(v_s_432_);
v___x_439_ = lean_box(0);
return v___x_439_;
}
else
{
lean_object* v___x_440_; 
v___x_440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_440_, 0, v_s_432_);
return v___x_440_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1(lean_object* v___x_458_, lean_object* v___x_459_, lean_object* v___x_460_, uint32_t v___x_461_, lean_object* v___x_462_, lean_object* v___x_463_, lean_object* v_s_464_, lean_object* v_inst_465_, lean_object* v_R_466_, lean_object* v_a_467_, lean_object* v_b_468_, lean_object* v_c_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___redArg(v___x_459_, v___x_460_, v___x_461_, v___x_463_, v_s_464_, v_a_467_, v_b_468_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1___boxed(lean_object* v___x_471_, lean_object* v___x_472_, lean_object* v___x_473_, lean_object* v___x_474_, lean_object* v___x_475_, lean_object* v___x_476_, lean_object* v_s_477_, lean_object* v_inst_478_, lean_object* v_R_479_, lean_object* v_a_480_, lean_object* v_b_481_, lean_object* v_c_482_){
_start:
{
uint32_t v___x_2683__boxed_483_; lean_object* v_res_484_; 
v___x_2683__boxed_483_ = lean_unbox_uint32(v___x_474_);
lean_dec(v___x_474_);
v_res_484_ = l_WellFounded_opaqueFix_u2083___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__1(v___x_471_, v___x_472_, v___x_473_, v___x_2683__boxed_483_, v___x_475_, v___x_476_, v_s_477_, v_inst_478_, v_R_479_, v_a_480_, v_b_481_, v_c_482_);
lean_dec_ref(v_s_477_);
lean_dec(v___x_476_);
lean_dec_ref(v___x_475_);
lean_dec(v___x_473_);
lean_dec(v___x_472_);
lean_dec_ref(v___x_471_);
return v_res_484_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_isTokenImpl(lean_object* v_s_485_){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_486_ = lean_string_utf8_byte_size(v_s_485_);
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_488_ = lean_nat_dec_eq(v___x_486_, v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v_decide_491_; 
v___x_489_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_489_, 0, v_s_485_);
lean_ctor_set(v___x_489_, 1, v___x_487_);
lean_ctor_set(v___x_489_, 2, v___x_486_);
v___x_490_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_unquoteHttpString_x3f_spec__0(v___x_489_, v___x_487_);
lean_dec_ref_known(v___x_489_, 3);
v_decide_491_ = lean_nat_dec_eq(v___x_490_, v___x_486_);
lean_dec(v___x_490_);
return v_decide_491_;
}
else
{
uint8_t v___x_492_; 
lean_dec_ref(v_s_485_);
v___x_492_ = 0;
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_isTokenImpl___boxed(lean_object* v_s_493_){
_start:
{
uint8_t v_res_494_; lean_object* v_r_495_; 
v_res_494_ = l_Std_Http_Internal_isTokenImpl(v_s_493_);
v_r_495_ = lean_box(v_res_494_);
return v_r_495_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_isFieldValueImpl_spec__0(lean_object* v_s_496_, lean_object* v_pos_497_){
_start:
{
lean_object* v_str_498_; lean_object* v_startInclusive_499_; lean_object* v_endExclusive_500_; lean_object* v___x_501_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v_decide_510_; 
v_str_498_ = lean_ctor_get(v_s_496_, 0);
v_startInclusive_499_ = lean_ctor_get(v_s_496_, 1);
v_endExclusive_500_ = lean_ctor_get(v_s_496_, 2);
v___x_501_ = lean_nat_add(v_startInclusive_499_, v_pos_497_);
v___x_508_ = lean_unsigned_to_nat(0u);
v___x_509_ = lean_nat_sub(v_endExclusive_500_, v___x_501_);
v_decide_510_ = lean_nat_dec_eq(v___x_508_, v___x_509_);
lean_dec(v___x_509_);
if (v_decide_510_ == 0)
{
uint32_t v___x_511_; uint32_t v___x_519_; uint8_t v___x_520_; 
v___x_511_ = lean_string_utf8_get_fast(v_str_498_, v___x_501_);
v___x_519_ = 33;
v___x_520_ = lean_uint32_dec_le(v___x_519_, v___x_511_);
if (v___x_520_ == 0)
{
goto v___jp_512_;
}
else
{
uint32_t v___x_521_; uint8_t v___x_522_; 
v___x_521_ = 126;
v___x_522_ = lean_uint32_dec_le(v___x_511_, v___x_521_);
if (v___x_522_ == 0)
{
goto v___jp_512_;
}
else
{
goto v___jp_502_;
}
}
v___jp_512_:
{
uint32_t v___x_513_; uint8_t v___x_514_; 
v___x_513_ = 128;
v___x_514_ = lean_uint32_dec_le(v___x_513_, v___x_511_);
if (v___x_514_ == 0)
{
uint32_t v___x_515_; uint8_t v___x_516_; 
v___x_515_ = 32;
v___x_516_ = lean_uint32_dec_eq(v___x_511_, v___x_515_);
if (v___x_516_ == 0)
{
uint32_t v___x_517_; uint8_t v___x_518_; 
v___x_517_ = 9;
v___x_518_ = lean_uint32_dec_eq(v___x_511_, v___x_517_);
if (v___x_518_ == 0)
{
lean_dec(v___x_501_);
return v_pos_497_;
}
else
{
goto v___jp_502_;
}
}
else
{
goto v___jp_502_;
}
}
else
{
goto v___jp_502_;
}
}
}
else
{
lean_dec(v___x_501_);
return v_pos_497_;
}
v___jp_502_:
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_503_ = lean_string_utf8_next_fast(v_str_498_, v___x_501_);
v___x_504_ = lean_nat_sub(v___x_503_, v___x_501_);
lean_dec(v___x_501_);
v___x_505_ = lean_nat_add(v_pos_497_, v___x_504_);
lean_dec(v___x_504_);
v___x_506_ = lean_nat_dec_lt(v_pos_497_, v___x_505_);
if (v___x_506_ == 0)
{
lean_dec(v___x_505_);
return v_pos_497_;
}
else
{
lean_dec(v_pos_497_);
v_pos_497_ = v___x_505_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_isFieldValueImpl_spec__0___boxed(lean_object* v_s_523_, lean_object* v_pos_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_isFieldValueImpl_spec__0(v_s_523_, v_pos_524_);
lean_dec_ref(v_s_523_);
return v_res_525_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_isFieldValueImpl(lean_object* v_s_526_){
_start:
{
uint32_t v___y_528_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v_decide_535_; 
v___x_531_ = lean_unsigned_to_nat(0u);
v___x_532_ = lean_string_utf8_byte_size(v_s_526_);
lean_inc_ref(v_s_526_);
v___x_533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_533_, 0, v_s_526_);
lean_ctor_set(v___x_533_, 1, v___x_531_);
lean_ctor_set(v___x_533_, 2, v___x_532_);
v___x_534_ = l_String_Slice_Pos_skipWhile___at___00Std_Http_Internal_isFieldValueImpl_spec__0(v___x_533_, v___x_531_);
v_decide_535_ = lean_nat_dec_eq(v___x_534_, v___x_532_);
lean_dec(v___x_534_);
if (v_decide_535_ == 0)
{
lean_dec_ref_known(v___x_533_, 3);
lean_dec_ref(v_s_526_);
return v_decide_535_;
}
else
{
uint8_t v_decide_545_; 
v_decide_545_ = lean_nat_dec_eq(v___x_531_, v___x_532_);
if (v_decide_545_ == 0)
{
uint32_t v___x_546_; uint32_t v___x_550_; uint8_t v___x_551_; 
v___x_546_ = lean_string_utf8_get_fast(v_s_526_, v___x_531_);
v___x_550_ = 33;
v___x_551_ = lean_uint32_dec_le(v___x_550_, v___x_546_);
if (v___x_551_ == 0)
{
goto v___jp_547_;
}
else
{
uint32_t v___x_552_; uint8_t v___x_553_; 
v___x_552_ = 126;
v___x_553_ = lean_uint32_dec_le(v___x_546_, v___x_552_);
if (v___x_553_ == 0)
{
goto v___jp_547_;
}
else
{
goto v___jp_536_;
}
}
v___jp_547_:
{
uint32_t v___x_548_; uint8_t v___x_549_; 
v___x_548_ = 128;
v___x_549_ = lean_uint32_dec_le(v___x_548_, v___x_546_);
if (v___x_549_ == 0)
{
lean_dec_ref_known(v___x_533_, 3);
lean_dec_ref(v_s_526_);
return v___x_549_;
}
else
{
goto v___jp_536_;
}
}
}
else
{
goto v___jp_536_;
}
}
v___jp_527_:
{
uint32_t v___x_529_; uint8_t v___x_530_; 
v___x_529_ = 128;
v___x_530_ = lean_uint32_dec_le(v___x_529_, v___y_528_);
return v___x_530_;
}
v___jp_536_:
{
lean_object* v___x_537_; 
v___x_537_ = l_String_Slice_Pos_prev_x3f(v___x_533_, v___x_532_);
lean_dec_ref_known(v___x_533_, 3);
if (!lean_is_scalar(v___x_537_))
{
lean_object* v_val_538_; uint8_t v_decide_539_; 
v_val_538_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_val_538_);
lean_dec_ref_known(v___x_537_, 1);
v_decide_539_ = lean_nat_dec_eq(v_val_538_, v___x_532_);
if (v_decide_539_ == 0)
{
uint32_t v___x_540_; uint32_t v___x_541_; uint8_t v___x_542_; 
v___x_540_ = lean_string_utf8_get_fast(v_s_526_, v_val_538_);
lean_dec(v_val_538_);
lean_dec_ref(v_s_526_);
v___x_541_ = 33;
v___x_542_ = lean_uint32_dec_le(v___x_541_, v___x_540_);
if (v___x_542_ == 0)
{
v___y_528_ = v___x_540_;
goto v___jp_527_;
}
else
{
uint32_t v___x_543_; uint8_t v___x_544_; 
v___x_543_ = 126;
v___x_544_ = lean_uint32_dec_le(v___x_540_, v___x_543_);
if (v___x_544_ == 0)
{
v___y_528_ = v___x_540_;
goto v___jp_527_;
}
else
{
return v___x_544_;
}
}
}
else
{
lean_dec(v_val_538_);
lean_dec_ref(v_s_526_);
return v_decide_535_;
}
}
else
{
lean_dec_ref(v_s_526_);
return v_decide_535_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_isFieldValueImpl___boxed(lean_object* v_s_554_){
_start:
{
uint8_t v_res_555_; lean_object* v_r_556_; 
v_res_555_ = l_Std_Http_Internal_isFieldValueImpl(v_s_554_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_ofAsciiBytes___redArg(lean_object* v_b_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = lean_string_from_utf8_unchecked(v_b_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_ofAsciiBytes(lean_object* v_b_559_, lean_object* v_h_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = lean_string_from_utf8_unchecked(v_b_559_);
return v___x_561_;
}
}
lean_object* runtime_initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal_Char(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Csimp(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_ToArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Internal_String(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_ToArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Internal_String(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(uint8_t builtin);
lean_object* initialize_Init_Grind(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Std_Http_Internal_Char(uint8_t builtin);
lean_object* initialize_Init_Data_String_Csimp(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Search(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_ToArray(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Internal_String(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Lemmas_Pattern_TakeDrop_Pred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Csimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_ToArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Internal_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Internal_String(builtin);
}
#ifdef __cplusplus
}
#endif
