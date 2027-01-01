// Lean compiler output
// Module: Std.Internal.Parsec.String
// Imports: public import Std.Internal.Parsec.Basic public import Init.Data.String.Slice.Pattern public import Init.Data.String.Termination import Init.Data.String.Length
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
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t l_String_Slice_Pos_get_x21(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_next_x21(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__1(lean_object*);
LEAN_EXPORT uint32_t l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__4(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__0_value;
static const lean_closure_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__1_value;
static const lean_closure_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__2 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__2_value;
static const lean_closure_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__3 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__3_value;
static const lean_closure_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__4, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__4 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__4_value;
static const lean_closure_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__5 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__5_value;
static const lean_ctor_object l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__0_value),((lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__1_value),((lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__2_value),((lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__3_value),((lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__4_value),((lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__5_value)}};
static const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__6 = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__6_value;
LEAN_EXPORT const lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw = (const lean_object*)&l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___closed__6_value;
static const lean_string_object l_Std_Internal_Parsec_String_Parser_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "offset "};
static const lean_object* l_Std_Internal_Parsec_String_Parser_run___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_Parser_run___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_Parsec_String_Parser_run___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Std_Internal_Parsec_String_Parser_run___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_String_Parser_run___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_Parsec_String_Parser_run___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unexpected end of input"};
static const lean_object* l_Std_Internal_Parsec_String_Parser_run___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Parsec_String_Parser_run___redArg___closed__2_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_Parser_run___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_Parser_run___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_String_pstring___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "expected: "};
static const lean_object* l_Std_Internal_Parsec_String_pstring___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_pstring___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_pstring(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_skipString(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_String_pchar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "expected: '"};
static const lean_object* l_Std_Internal_Parsec_String_pchar___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_pchar___closed__0_value;
static const lean_string_object l_Std_Internal_Parsec_String_pchar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Internal_Parsec_String_pchar___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_String_pchar___closed__1_value;
static const lean_string_object l_Std_Internal_Parsec_String_pchar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Std_Internal_Parsec_String_pchar___closed__2 = (const lean_object*)&l_Std_Internal_Parsec_String_pchar___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_pchar(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_pchar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_skipChar(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_skipChar___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Parsec_String_digit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "digit expected"};
static const lean_object* l_Std_Internal_Parsec_String_digit___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_digit___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_String_digit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_String_digit___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_String_digit___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_String_digit___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_digit(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitToNat(uint32_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitToNat___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_digits(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_String_hexDigit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "hex digit expected"};
static const lean_object* l_Std_Internal_Parsec_String_hexDigit___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_hexDigit___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_String_hexDigit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_String_hexDigit___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_String_hexDigit___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_String_hexDigit___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_hexDigit(lean_object*);
static const lean_string_object l_Std_Internal_Parsec_String_asciiLetter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ASCII letter expected"};
static const lean_object* l_Std_Internal_Parsec_String_asciiLetter___closed__0 = (const lean_object*)&l_Std_Internal_Parsec_String_asciiLetter___closed__0_value;
static const lean_ctor_object l_Std_Internal_Parsec_String_asciiLetter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Parsec_String_asciiLetter___closed__0_value)}};
static const lean_object* l_Std_Internal_Parsec_String_asciiLetter___closed__1 = (const lean_object*)&l_Std_Internal_Parsec_String_asciiLetter___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_asciiLetter(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_ws(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_take(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0(lean_object* v_it_1_){
_start:
{
lean_object* v_snd_2_; 
v_snd_2_ = lean_ctor_get(v_it_1_, 1);
lean_inc(v_snd_2_);
return v_snd_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0___boxed(lean_object* v_it_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__0(v_it_3_);
lean_dec_ref(v_it_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__1(lean_object* v_it_5_){
_start:
{
lean_object* v_fst_6_; lean_object* v_snd_7_; lean_object* v___x_9_; uint8_t v_isShared_10_; uint8_t v_isSharedCheck_18_; 
v_fst_6_ = lean_ctor_get(v_it_5_, 0);
v_snd_7_ = lean_ctor_get(v_it_5_, 1);
v_isSharedCheck_18_ = !lean_is_exclusive(v_it_5_);
if (v_isSharedCheck_18_ == 0)
{
v___x_9_ = v_it_5_;
v_isShared_10_ = v_isSharedCheck_18_;
goto v_resetjp_8_;
}
else
{
lean_inc(v_snd_7_);
lean_inc(v_fst_6_);
lean_dec(v_it_5_);
v___x_9_ = lean_box(0);
v_isShared_10_ = v_isSharedCheck_18_;
goto v_resetjp_8_;
}
v_resetjp_8_:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_16_; 
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = lean_string_utf8_byte_size(v_fst_6_);
lean_inc(v_fst_6_);
v___x_13_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_13_, 0, v_fst_6_);
lean_ctor_set(v___x_13_, 1, v___x_11_);
lean_ctor_set(v___x_13_, 2, v___x_12_);
v___x_14_ = l_String_Slice_Pos_next_x21(v___x_13_, v_snd_7_);
lean_dec(v_snd_7_);
lean_dec_ref_known(v___x_13_, 3);
if (v_isShared_10_ == 0)
{
lean_ctor_set(v___x_9_, 1, v___x_14_);
v___x_16_ = v___x_9_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_17_; 
v_reuseFailAlloc_17_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_17_, 0, v_fst_6_);
lean_ctor_set(v_reuseFailAlloc_17_, 1, v___x_14_);
v___x_16_ = v_reuseFailAlloc_17_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
return v___x_16_;
}
}
}
}
LEAN_EXPORT uint32_t l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2(lean_object* v_it_19_){
_start:
{
lean_object* v_fst_20_; lean_object* v_snd_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; uint32_t v___x_25_; 
v_fst_20_ = lean_ctor_get(v_it_19_, 0);
v_snd_21_ = lean_ctor_get(v_it_19_, 1);
v___x_22_ = lean_unsigned_to_nat(0u);
v___x_23_ = lean_string_utf8_byte_size(v_fst_20_);
lean_inc(v_fst_20_);
v___x_24_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_24_, 0, v_fst_20_);
lean_ctor_set(v___x_24_, 1, v___x_22_);
lean_ctor_set(v___x_24_, 2, v___x_23_);
v___x_25_ = l_String_Slice_Pos_get_x21(v___x_24_, v_snd_21_);
lean_dec_ref_known(v___x_24_, 3);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2___boxed(lean_object* v_it_26_){
_start:
{
uint32_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__2(v_it_26_);
lean_dec_ref(v_it_26_);
v_r_28_ = lean_box_uint32(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3(lean_object* v_it_29_){
_start:
{
lean_object* v_fst_30_; lean_object* v_snd_31_; lean_object* v___x_32_; uint8_t v_decide_33_; 
v_fst_30_ = lean_ctor_get(v_it_29_, 0);
v_snd_31_ = lean_ctor_get(v_it_29_, 1);
v___x_32_ = lean_string_utf8_byte_size(v_fst_30_);
v_decide_33_ = lean_nat_dec_eq(v_snd_31_, v___x_32_);
if (v_decide_33_ == 0)
{
uint8_t v___x_34_; 
v___x_34_ = 1;
return v___x_34_;
}
else
{
uint8_t v___x_35_; 
v___x_35_ = 0;
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3___boxed(lean_object* v_it_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__3(v_it_36_);
lean_dec_ref(v_it_36_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__4(lean_object* v_it_39_, lean_object* v_h_40_){
_start:
{
lean_object* v_fst_41_; lean_object* v_snd_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_50_; 
v_fst_41_ = lean_ctor_get(v_it_39_, 0);
v_snd_42_ = lean_ctor_get(v_it_39_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_it_39_);
if (v_isSharedCheck_50_ == 0)
{
v___x_44_ = v_it_39_;
v_isShared_45_ = v_isSharedCheck_50_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_snd_42_);
lean_inc(v_fst_41_);
lean_dec(v_it_39_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_50_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_46_ = lean_string_utf8_next_fast(v_fst_41_, v_snd_42_);
lean_dec(v_snd_42_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 1, v___x_46_);
v___x_48_ = v___x_44_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_fst_41_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v___x_46_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
}
LEAN_EXPORT uint32_t l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5(lean_object* v_it_51_, lean_object* v_h_52_){
_start:
{
lean_object* v_fst_53_; lean_object* v_snd_54_; uint32_t v___x_55_; 
v_fst_53_ = lean_ctor_get(v_it_51_, 0);
v_snd_54_ = lean_ctor_get(v_it_51_, 1);
v___x_55_ = lean_string_utf8_get_fast(v_fst_53_, v_snd_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5___boxed(lean_object* v_it_56_, lean_object* v_h_57_){
_start:
{
uint32_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = l_Std_Internal_Parsec_String_instInputSigmaStringPosCharRaw___lam__5(v_it_56_, v_h_57_);
lean_dec_ref(v_it_56_);
v_r_59_ = lean_box_uint32(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run___redArg(lean_object* v_p_77_, lean_object* v_s_78_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_79_ = lean_unsigned_to_nat(0u);
v___x_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_80_, 0, v_s_78_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = lean_apply_1(v_p_77_, v___x_80_);
if (lean_ptr_tag(v___x_81_) == 0)
{
lean_object* v_res_82_; uint8_t v_tag_83_; 
v_res_82_ = lean_ctor_get(v___x_81_, 1);
lean_inc(v_res_82_);
lean_dec_ref_known(v___x_81_, 2);
v_tag_83_ = 1;
struct lean_results_1 _res = {v_res_82_, v_tag_83_};
return _res;
}
else
{
lean_object* v_pos_84_; lean_object* v_err_85_; lean_object* v_snd_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___y_96_; 
v_pos_84_ = lean_ctor_get(v___x_81_, 0);
lean_inc(v_pos_84_);
v_err_85_ = lean_ctor_get(v___x_81_, 1);
lean_inc(v_err_85_);
lean_dec_ref_known(v___x_81_, 2);
v_snd_86_ = lean_ctor_get(v_pos_84_, 1);
lean_inc(v_snd_86_);
lean_dec(v_pos_84_);
v___x_87_ = ((lean_object*)(l_Std_Internal_Parsec_String_Parser_run___redArg___closed__0));
v___x_88_ = l_Nat_reprFast(v_snd_86_);
lean_dec(v_snd_86_);
v___x_89_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
v___x_90_ = l_Std_Format_defWidth;
v___x_91_ = l_Std_Format_pretty(v___x_89_, v___x_90_, v___x_79_, v___x_79_);
v___x_92_ = lean_string_append(v___x_87_, v___x_91_);
lean_dec_ref(v___x_91_);
v___x_93_ = ((lean_object*)(l_Std_Internal_Parsec_String_Parser_run___redArg___closed__1));
v___x_94_ = lean_string_append(v___x_92_, v___x_93_);
if (!lean_is_scalar(v_err_85_))
{
lean_object* v_s_100_; 
v_s_100_ = lean_ctor_get(v_err_85_, 0);
lean_inc_ref(v_s_100_);
lean_dec_ref_known(v_err_85_, 1);
v___y_96_ = v_s_100_;
goto v___jp_95_;
}
else
{
lean_object* v___x_99_; 
v___x_99_ = ((lean_object*)(l_Std_Internal_Parsec_String_Parser_run___redArg___closed__2));
v___y_96_ = v___x_99_;
goto v___jp_95_;
}
v___jp_95_:
{
lean_object* v___x_97_; uint8_t v_tag_98_; 
v___x_97_ = lean_string_append(v___x_94_, v___y_96_);
lean_dec_ref(v___y_96_);
v_tag_98_ = 0;
struct lean_results_1 _res = {v___x_97_, v_tag_98_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_Parser_run___redArg___boxed(lean_object* v_p_101_, lean_object* v_s_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l_Std_Internal_Parsec_String_Parser_run___redArg(v_p_101_, v_s_102_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Internal_Parsec_String_Parser_run(lean_object* v_00_u03b1_104_, lean_object* v_p_105_, lean_object* v_s_106_){
_start:
{
return l_Std_Internal_Parsec_String_Parser_run___redArg(v_p_105_, v_s_106_);
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_Parser_run___boxed(lean_object* v_00_u03b1_109_, lean_object* v_p_110_, lean_object* v_s_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Std_Internal_Parsec_String_Parser_run(v_00_u03b1_109_, v_p_110_, v_s_111_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_pstring(lean_object* v_s_114_, lean_object* v_it_115_){
_start:
{
lean_object* v_fst_121_; lean_object* v_snd_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; 
v_fst_121_ = lean_ctor_get(v_it_115_, 0);
v_snd_122_ = lean_ctor_get(v_it_115_, 1);
v___x_123_ = lean_string_utf8_byte_size(v_fst_121_);
v___x_124_ = lean_string_utf8_byte_size(v_s_114_);
v___x_125_ = lean_nat_sub(v___x_123_, v_snd_122_);
v___x_126_ = lean_nat_dec_le(v___x_124_, v___x_125_);
lean_dec(v___x_125_);
if (v___x_126_ == 0)
{
goto v___jp_116_;
}
else
{
lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_string_memcmp(v_fst_121_, v_s_114_, v_snd_122_, v___x_127_, v___x_124_);
if (v___x_128_ == 0)
{
goto v___jp_116_;
}
else
{
lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_139_; 
lean_inc(v_snd_122_);
lean_inc(v_fst_121_);
v_isSharedCheck_139_ = !lean_is_exclusive(v_it_115_);
if (v_isSharedCheck_139_ == 0)
{
lean_object* v_unused_140_; lean_object* v_unused_141_; 
v_unused_140_ = lean_ctor_get(v_it_115_, 1);
lean_dec(v_unused_140_);
v_unused_141_ = lean_ctor_get(v_it_115_, 0);
lean_dec(v_unused_141_);
v___x_130_ = v_it_115_;
v_isShared_131_ = v_isSharedCheck_139_;
goto v_resetjp_129_;
}
else
{
lean_dec(v_it_115_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_139_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_136_; 
v___x_132_ = lean_string_length(v_s_114_);
lean_inc(v_fst_121_);
v___x_133_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_133_, 0, v_fst_121_);
lean_ctor_set(v___x_133_, 1, v___x_127_);
lean_ctor_set(v___x_133_, 2, v___x_123_);
v___x_134_ = l_String_Slice_Pos_nextn(v___x_133_, v_snd_122_, v___x_132_);
lean_dec_ref_known(v___x_133_, 3);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 1, v___x_134_);
v___x_136_ = v___x_130_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_fst_121_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v___x_134_);
v___x_136_ = v_reuseFailAlloc_138_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
lean_object* v___x_137_; 
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v_s_114_);
return v___x_137_;
}
}
}
}
v___jp_116_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_117_ = ((lean_object*)(l_Std_Internal_Parsec_String_pstring___closed__0));
v___x_118_ = lean_string_append(v___x_117_, v_s_114_);
lean_dec_ref(v_s_114_);
v___x_119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
v___x_120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_120_, 0, v_it_115_);
lean_ctor_set(v___x_120_, 1, v___x_119_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_skipString(lean_object* v_s_142_, lean_object* v_a_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_Std_Internal_Parsec_String_pstring(v_s_142_, v_a_143_);
if (lean_ptr_tag(v___x_144_) == 0)
{
lean_object* v_pos_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_153_; 
v_pos_145_ = lean_ctor_get(v___x_144_, 0);
v_isSharedCheck_153_ = !lean_is_exclusive(v___x_144_);
if (v_isSharedCheck_153_ == 0)
{
lean_object* v_unused_154_; 
v_unused_154_ = lean_ctor_get(v___x_144_, 1);
lean_dec(v_unused_154_);
v___x_147_ = v___x_144_;
v_isShared_148_ = v_isSharedCheck_153_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_pos_145_);
lean_dec(v___x_144_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_153_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_149_; lean_object* v___x_151_; 
v___x_149_ = lean_box(0);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 1, v___x_149_);
v___x_151_ = v___x_147_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_pos_145_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v___x_149_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
return v___x_151_;
}
}
}
else
{
lean_object* v_pos_155_; lean_object* v_err_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_163_; 
v_pos_155_ = lean_ctor_get(v___x_144_, 0);
v_err_156_ = lean_ctor_get(v___x_144_, 1);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_144_);
if (v_isSharedCheck_163_ == 0)
{
v___x_158_ = v___x_144_;
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_err_156_);
lean_inc(v_pos_155_);
lean_dec(v___x_144_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_159_ == 0)
{
v___x_161_ = v___x_158_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_pos_155_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_err_156_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_pchar(uint32_t v_c_167_, lean_object* v_a_168_){
_start:
{
lean_object* v_fst_169_; lean_object* v_snd_170_; lean_object* v___x_171_; uint8_t v_decide_172_; 
v_fst_169_ = lean_ctor_get(v_a_168_, 0);
v_snd_170_ = lean_ctor_get(v_a_168_, 1);
v___x_171_ = lean_string_utf8_byte_size(v_fst_169_);
v_decide_172_ = lean_nat_dec_eq(v_snd_170_, v___x_171_);
if (v_decide_172_ == 0)
{
uint32_t v_c_173_; uint8_t v___x_174_; 
v_c_173_ = lean_string_utf8_get_fast(v_fst_169_, v_snd_170_);
v___x_174_ = lean_uint32_dec_eq(v_c_173_, v_c_167_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_175_ = ((lean_object*)(l_Std_Internal_Parsec_String_pchar___closed__0));
v___x_176_ = ((lean_object*)(l_Std_Internal_Parsec_String_pchar___closed__1));
v___x_177_ = lean_string_push(v___x_176_, v_c_167_);
v___x_178_ = lean_string_append(v___x_175_, v___x_177_);
lean_dec_ref(v___x_177_);
v___x_179_ = ((lean_object*)(l_Std_Internal_Parsec_String_pchar___closed__2));
v___x_180_ = lean_string_append(v___x_178_, v___x_179_);
v___x_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
v___x_182_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_182_, 0, v_a_168_);
lean_ctor_set(v___x_182_, 1, v___x_181_);
return v___x_182_;
}
else
{
lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_192_; 
lean_inc(v_snd_170_);
lean_inc(v_fst_169_);
v_isSharedCheck_192_ = !lean_is_exclusive(v_a_168_);
if (v_isSharedCheck_192_ == 0)
{
lean_object* v_unused_193_; lean_object* v_unused_194_; 
v_unused_193_ = lean_ctor_get(v_a_168_, 1);
lean_dec(v_unused_193_);
v_unused_194_ = lean_ctor_get(v_a_168_, 0);
lean_dec(v_unused_194_);
v___x_184_ = v_a_168_;
v_isShared_185_ = v_isSharedCheck_192_;
goto v_resetjp_183_;
}
else
{
lean_dec(v_a_168_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_192_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v_it_x27_188_; 
v___x_186_ = lean_string_utf8_next_fast(v_fst_169_, v_snd_170_);
lean_dec(v_snd_170_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v___x_186_);
v_it_x27_188_ = v___x_184_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_fst_169_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v___x_186_);
v_it_x27_188_ = v_reuseFailAlloc_191_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_box_uint32(v_c_167_);
v___x_190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_190_, 0, v_it_x27_188_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
return v___x_190_;
}
}
}
}
else
{
lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_195_ = lean_box(0);
v___x_196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_196_, 0, v_a_168_);
lean_ctor_set(v___x_196_, 1, v___x_195_);
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_pchar___boxed(lean_object* v_c_197_, lean_object* v_a_198_){
_start:
{
uint32_t v_c_boxed_199_; lean_object* v_res_200_; 
v_c_boxed_199_ = lean_unbox_uint32(v_c_197_);
lean_dec(v_c_197_);
v_res_200_ = l_Std_Internal_Parsec_String_pchar(v_c_boxed_199_, v_a_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_skipChar(uint32_t v_c_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_fst_203_; lean_object* v_snd_204_; lean_object* v___x_205_; uint8_t v_decide_206_; 
v_fst_203_ = lean_ctor_get(v_a_202_, 0);
v_snd_204_ = lean_ctor_get(v_a_202_, 1);
v___x_205_ = lean_string_utf8_byte_size(v_fst_203_);
v_decide_206_ = lean_nat_dec_eq(v_snd_204_, v___x_205_);
if (v_decide_206_ == 0)
{
uint32_t v_c_207_; uint8_t v___x_208_; 
v_c_207_ = lean_string_utf8_get_fast(v_fst_203_, v_snd_204_);
v___x_208_ = lean_uint32_dec_eq(v_c_207_, v_c_201_);
if (v___x_208_ == 0)
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_209_ = ((lean_object*)(l_Std_Internal_Parsec_String_pchar___closed__0));
v___x_210_ = ((lean_object*)(l_Std_Internal_Parsec_String_pchar___closed__1));
v___x_211_ = lean_string_push(v___x_210_, v_c_201_);
v___x_212_ = lean_string_append(v___x_209_, v___x_211_);
lean_dec_ref(v___x_211_);
v___x_213_ = ((lean_object*)(l_Std_Internal_Parsec_String_pchar___closed__2));
v___x_214_ = lean_string_append(v___x_212_, v___x_213_);
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
v___x_216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_216_, 0, v_a_202_);
lean_ctor_set(v___x_216_, 1, v___x_215_);
return v___x_216_;
}
else
{
lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_226_; 
lean_inc(v_snd_204_);
lean_inc(v_fst_203_);
v_isSharedCheck_226_ = !lean_is_exclusive(v_a_202_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_227_ = lean_ctor_get(v_a_202_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_a_202_, 0);
lean_dec(v_unused_228_);
v___x_218_ = v_a_202_;
v_isShared_219_ = v_isSharedCheck_226_;
goto v_resetjp_217_;
}
else
{
lean_dec(v_a_202_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_226_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_220_; lean_object* v_it_x27_222_; 
v___x_220_ = lean_string_utf8_next_fast(v_fst_203_, v_snd_204_);
lean_dec(v_snd_204_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 1, v___x_220_);
v_it_x27_222_ = v___x_218_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_fst_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v___x_220_);
v_it_x27_222_ = v_reuseFailAlloc_225_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_box(0);
v___x_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_224_, 0, v_it_x27_222_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
return v___x_224_;
}
}
}
}
else
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = lean_box(0);
v___x_230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_230_, 0, v_a_202_);
lean_ctor_set(v___x_230_, 1, v___x_229_);
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_skipChar___boxed(lean_object* v_c_231_, lean_object* v_a_232_){
_start:
{
uint32_t v_c_boxed_233_; lean_object* v_res_234_; 
v_c_boxed_233_ = lean_unbox_uint32(v_c_231_);
lean_dec(v_c_231_);
v_res_234_ = l_Std_Internal_Parsec_String_skipChar(v_c_boxed_233_, v_a_232_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_digit(lean_object* v_a_238_){
_start:
{
lean_object* v_fst_242_; lean_object* v_snd_243_; lean_object* v___x_244_; uint8_t v_decide_245_; 
v_fst_242_ = lean_ctor_get(v_a_238_, 0);
v_snd_243_ = lean_ctor_get(v_a_238_, 1);
v___x_244_ = lean_string_utf8_byte_size(v_fst_242_);
v_decide_245_ = lean_nat_dec_eq(v_snd_243_, v___x_244_);
if (v_decide_245_ == 0)
{
uint32_t v_c_246_; uint32_t v___x_247_; uint8_t v___x_248_; 
v_c_246_ = lean_string_utf8_get_fast(v_fst_242_, v_snd_243_);
v___x_247_ = 48;
v___x_248_ = lean_uint32_dec_le(v___x_247_, v_c_246_);
if (v___x_248_ == 0)
{
goto v___jp_239_;
}
else
{
uint32_t v___x_249_; uint8_t v___x_250_; 
v___x_249_ = 57;
v___x_250_ = lean_uint32_dec_le(v_c_246_, v___x_249_);
if (v___x_250_ == 0)
{
goto v___jp_239_;
}
else
{
lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_260_; 
lean_inc(v_snd_243_);
lean_inc(v_fst_242_);
v_isSharedCheck_260_ = !lean_is_exclusive(v_a_238_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; lean_object* v_unused_262_; 
v_unused_261_ = lean_ctor_get(v_a_238_, 1);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_a_238_, 0);
lean_dec(v_unused_262_);
v___x_252_ = v_a_238_;
v_isShared_253_ = v_isSharedCheck_260_;
goto v_resetjp_251_;
}
else
{
lean_dec(v_a_238_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_260_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; lean_object* v_it_x27_256_; 
v___x_254_ = lean_string_utf8_next_fast(v_fst_242_, v_snd_243_);
lean_dec(v_snd_243_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 1, v___x_254_);
v_it_x27_256_ = v___x_252_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_fst_242_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v___x_254_);
v_it_x27_256_ = v_reuseFailAlloc_259_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = lean_box_uint32(v_c_246_);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v_it_x27_256_);
lean_ctor_set(v___x_258_, 1, v___x_257_);
return v___x_258_;
}
}
}
}
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_263_ = lean_box(0);
v___x_264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_264_, 0, v_a_238_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
return v___x_264_;
}
v___jp_239_:
{
lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_240_ = ((lean_object*)(l_Std_Internal_Parsec_String_digit___closed__1));
v___x_241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_241_, 0, v_a_238_);
lean_ctor_set(v___x_241_, 1, v___x_240_);
return v___x_241_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitToNat(uint32_t v_b_265_){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = lean_uint32_to_nat(v_b_265_);
v___x_267_ = lean_unsigned_to_nat(48u);
v___x_268_ = lean_nat_sub(v___x_266_, v___x_267_);
lean_dec(v___x_266_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitToNat___boxed(lean_object* v_b_269_){
_start:
{
uint32_t v_b_boxed_270_; lean_object* v_res_271_; 
v_b_boxed_270_ = lean_unbox_uint32(v_b_269_);
lean_dec(v_b_269_);
v_res_271_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitToNat(v_b_boxed_270_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(lean_object* v_s_272_, lean_object* v_it_273_, lean_object* v_acc_274_){
_start:
{
lean_object* v___x_275_; uint8_t v_decide_276_; 
v___x_275_ = lean_string_utf8_byte_size(v_s_272_);
v_decide_276_ = lean_nat_dec_eq(v_it_273_, v___x_275_);
if (v_decide_276_ == 0)
{
uint32_t v_candidate_277_; uint32_t v___x_278_; uint8_t v___x_279_; 
v_candidate_277_ = lean_string_utf8_get_fast(v_s_272_, v_it_273_);
v___x_278_ = 48;
v___x_279_ = lean_uint32_dec_le(v___x_278_, v_candidate_277_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; 
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v_acc_274_);
lean_ctor_set(v___x_280_, 1, v_it_273_);
return v___x_280_;
}
else
{
uint32_t v___x_281_; uint8_t v___x_282_; 
v___x_281_ = 57;
v___x_282_ = lean_uint32_dec_le(v_candidate_277_, v___x_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; 
v___x_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_283_, 0, v_acc_274_);
lean_ctor_set(v___x_283_, 1, v_it_273_);
return v___x_283_;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v_digit_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v_acc_289_; lean_object* v___x_290_; 
v___x_284_ = lean_uint32_to_nat(v_candidate_277_);
v___x_285_ = lean_unsigned_to_nat(48u);
v_digit_286_ = lean_nat_sub(v___x_284_, v___x_285_);
lean_dec(v___x_284_);
v___x_287_ = lean_unsigned_to_nat(10u);
v___x_288_ = lean_nat_mul(v_acc_274_, v___x_287_);
lean_dec(v_acc_274_);
v_acc_289_ = lean_nat_add(v___x_288_, v_digit_286_);
lean_dec(v_digit_286_);
lean_dec(v___x_288_);
v___x_290_ = lean_string_utf8_next_fast(v_s_272_, v_it_273_);
lean_dec(v_it_273_);
v_it_273_ = v___x_290_;
v_acc_274_ = v_acc_289_;
goto _start;
}
}
}
else
{
lean_object* v___x_292_; 
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v_acc_274_);
lean_ctor_set(v___x_292_, 1, v_it_273_);
return v___x_292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go___boxed(lean_object* v_s_293_, lean_object* v_it_294_, lean_object* v_acc_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(v_s_293_, v_it_294_, v_acc_295_);
lean_dec_ref(v_s_293_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore(lean_object* v_acc_297_, lean_object* v_it_298_){
_start:
{
lean_object* v_fst_299_; lean_object* v_snd_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_317_; 
v_fst_299_ = lean_ctor_get(v_it_298_, 0);
v_snd_300_ = lean_ctor_get(v_it_298_, 1);
v_isSharedCheck_317_ = !lean_is_exclusive(v_it_298_);
if (v_isSharedCheck_317_ == 0)
{
v___x_302_ = v_it_298_;
v_isShared_303_ = v_isSharedCheck_317_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_snd_300_);
lean_inc(v_fst_299_);
lean_dec(v_it_298_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_317_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; lean_object* v_fst_305_; lean_object* v_snd_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_316_; 
v___x_304_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(v_fst_299_, v_snd_300_, v_acc_297_);
v_fst_305_ = lean_ctor_get(v___x_304_, 0);
v_snd_306_ = lean_ctor_get(v___x_304_, 1);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_316_ == 0)
{
v___x_308_ = v___x_304_;
v_isShared_309_ = v_isSharedCheck_316_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_snd_306_);
lean_inc(v_fst_305_);
lean_dec(v___x_304_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_316_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v___x_311_; 
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v_snd_306_);
v___x_311_ = v___x_302_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_fst_299_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_snd_306_);
v___x_311_ = v_reuseFailAlloc_315_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_313_; 
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 1, v_fst_305_);
lean_ctor_set(v___x_308_, 0, v___x_311_);
v___x_313_ = v___x_308_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_311_);
lean_ctor_set(v_reuseFailAlloc_314_, 1, v_fst_305_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_digits(lean_object* v_a_318_){
_start:
{
lean_object* v_fst_322_; lean_object* v_snd_323_; lean_object* v___x_324_; uint8_t v_decide_325_; 
v_fst_322_ = lean_ctor_get(v_a_318_, 0);
v_snd_323_ = lean_ctor_get(v_a_318_, 1);
v___x_324_ = lean_string_utf8_byte_size(v_fst_322_);
v_decide_325_ = lean_nat_dec_eq(v_snd_323_, v___x_324_);
if (v_decide_325_ == 0)
{
uint32_t v_c_326_; uint32_t v___x_327_; uint8_t v___x_328_; 
v_c_326_ = lean_string_utf8_get_fast(v_fst_322_, v_snd_323_);
v___x_327_ = 48;
v___x_328_ = lean_uint32_dec_le(v___x_327_, v_c_326_);
if (v___x_328_ == 0)
{
goto v___jp_319_;
}
else
{
uint32_t v___x_329_; uint8_t v___x_330_; 
v___x_329_ = 57;
v___x_330_ = lean_uint32_dec_le(v_c_326_, v___x_329_);
if (v___x_330_ == 0)
{
goto v___jp_319_;
}
else
{
lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_351_; 
lean_inc(v_snd_323_);
lean_inc(v_fst_322_);
v_isSharedCheck_351_ = !lean_is_exclusive(v_a_318_);
if (v_isSharedCheck_351_ == 0)
{
lean_object* v_unused_352_; lean_object* v_unused_353_; 
v_unused_352_ = lean_ctor_get(v_a_318_, 1);
lean_dec(v_unused_352_);
v_unused_353_ = lean_ctor_get(v_a_318_, 0);
lean_dec(v_unused_353_);
v___x_332_ = v_a_318_;
v_isShared_333_ = v_isSharedCheck_351_;
goto v_resetjp_331_;
}
else
{
lean_dec(v_a_318_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_351_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_fst_339_; lean_object* v_snd_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_350_; 
v___x_334_ = lean_string_utf8_next_fast(v_fst_322_, v_snd_323_);
lean_dec(v_snd_323_);
v___x_335_ = lean_uint32_to_nat(v_c_326_);
v___x_336_ = lean_unsigned_to_nat(48u);
v___x_337_ = lean_nat_sub(v___x_335_, v___x_336_);
lean_dec(v___x_335_);
v___x_338_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_digitsCore_go(v_fst_322_, v___x_334_, v___x_337_);
v_fst_339_ = lean_ctor_get(v___x_338_, 0);
v_snd_340_ = lean_ctor_get(v___x_338_, 1);
v_isSharedCheck_350_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_350_ == 0)
{
v___x_342_ = v___x_338_;
v_isShared_343_ = v_isSharedCheck_350_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_snd_340_);
lean_inc(v_fst_339_);
lean_dec(v___x_338_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_350_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_345_; 
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 1, v_snd_340_);
v___x_345_ = v___x_332_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_fst_322_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_snd_340_);
v___x_345_ = v_reuseFailAlloc_349_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_347_; 
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 1, v_fst_339_);
lean_ctor_set(v___x_342_, 0, v___x_345_);
v___x_347_ = v___x_342_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v___x_345_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_fst_339_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = lean_box(0);
v___x_355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_355_, 0, v_a_318_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
return v___x_355_;
}
v___jp_319_:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = ((lean_object*)(l_Std_Internal_Parsec_String_digit___closed__1));
v___x_321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_321_, 0, v_a_318_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
return v___x_321_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_hexDigit(lean_object* v_a_359_){
_start:
{
lean_object* v_fst_363_; lean_object* v_snd_364_; lean_object* v___x_365_; uint8_t v_decide_366_; 
v_fst_363_ = lean_ctor_get(v_a_359_, 0);
v_snd_364_ = lean_ctor_get(v_a_359_, 1);
v___x_365_ = lean_string_utf8_byte_size(v_fst_363_);
v_decide_366_ = lean_nat_dec_eq(v_snd_364_, v___x_365_);
if (v_decide_366_ == 0)
{
uint32_t v_c_367_; lean_object* v___x_368_; lean_object* v_it_x27_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint32_t v___x_382_; uint8_t v___x_383_; 
v_c_367_ = lean_string_utf8_get_fast(v_fst_363_, v_snd_364_);
v___x_368_ = lean_string_utf8_next_fast(v_fst_363_, v_snd_364_);
lean_inc(v_fst_363_);
v_it_x27_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_369_, 0, v_fst_363_);
lean_ctor_set(v_it_x27_369_, 1, v___x_368_);
v___x_370_ = lean_box_uint32(v_c_367_);
v___x_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_371_, 0, v_it_x27_369_);
lean_ctor_set(v___x_371_, 1, v___x_370_);
v___x_382_ = 48;
v___x_383_ = lean_uint32_dec_le(v___x_382_, v_c_367_);
if (v___x_383_ == 0)
{
goto v___jp_377_;
}
else
{
uint32_t v___x_384_; uint8_t v___x_385_; 
v___x_384_ = 57;
v___x_385_ = lean_uint32_dec_le(v_c_367_, v___x_384_);
if (v___x_385_ == 0)
{
goto v___jp_377_;
}
else
{
lean_dec_ref(v_a_359_);
return v___x_371_;
}
}
v___jp_372_:
{
uint32_t v___x_373_; uint8_t v___x_374_; 
v___x_373_ = 65;
v___x_374_ = lean_uint32_dec_le(v___x_373_, v_c_367_);
if (v___x_374_ == 0)
{
lean_dec_ref_known(v___x_371_, 2);
goto v___jp_360_;
}
else
{
uint32_t v___x_375_; uint8_t v___x_376_; 
v___x_375_ = 70;
v___x_376_ = lean_uint32_dec_le(v_c_367_, v___x_375_);
if (v___x_376_ == 0)
{
lean_dec_ref_known(v___x_371_, 2);
goto v___jp_360_;
}
else
{
lean_dec_ref(v_a_359_);
return v___x_371_;
}
}
}
v___jp_377_:
{
uint32_t v___x_378_; uint8_t v___x_379_; 
v___x_378_ = 97;
v___x_379_ = lean_uint32_dec_le(v___x_378_, v_c_367_);
if (v___x_379_ == 0)
{
goto v___jp_372_;
}
else
{
uint32_t v___x_380_; uint8_t v___x_381_; 
v___x_380_ = 102;
v___x_381_ = lean_uint32_dec_le(v_c_367_, v___x_380_);
if (v___x_381_ == 0)
{
goto v___jp_372_;
}
else
{
lean_dec_ref(v_a_359_);
return v___x_371_;
}
}
}
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_386_ = lean_box(0);
v___x_387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_387_, 0, v_a_359_);
lean_ctor_set(v___x_387_, 1, v___x_386_);
return v___x_387_;
}
v___jp_360_:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = ((lean_object*)(l_Std_Internal_Parsec_String_hexDigit___closed__1));
v___x_362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_362_, 0, v_a_359_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
return v___x_362_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_asciiLetter(lean_object* v_a_391_){
_start:
{
lean_object* v_fst_395_; lean_object* v_snd_396_; lean_object* v___x_397_; uint8_t v_decide_398_; 
v_fst_395_ = lean_ctor_get(v_a_391_, 0);
v_snd_396_ = lean_ctor_get(v_a_391_, 1);
v___x_397_ = lean_string_utf8_byte_size(v_fst_395_);
v_decide_398_ = lean_nat_dec_eq(v_snd_396_, v___x_397_);
if (v_decide_398_ == 0)
{
uint32_t v_c_399_; lean_object* v___x_400_; lean_object* v_it_x27_401_; lean_object* v___x_402_; lean_object* v___x_403_; uint32_t v___x_409_; uint8_t v___x_410_; 
v_c_399_ = lean_string_utf8_get_fast(v_fst_395_, v_snd_396_);
v___x_400_ = lean_string_utf8_next_fast(v_fst_395_, v_snd_396_);
lean_inc(v_fst_395_);
v_it_x27_401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_it_x27_401_, 0, v_fst_395_);
lean_ctor_set(v_it_x27_401_, 1, v___x_400_);
v___x_402_ = lean_box_uint32(v_c_399_);
v___x_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_403_, 0, v_it_x27_401_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
v___x_409_ = 65;
v___x_410_ = lean_uint32_dec_le(v___x_409_, v_c_399_);
if (v___x_410_ == 0)
{
goto v___jp_404_;
}
else
{
uint32_t v___x_411_; uint8_t v___x_412_; 
v___x_411_ = 90;
v___x_412_ = lean_uint32_dec_le(v_c_399_, v___x_411_);
if (v___x_412_ == 0)
{
goto v___jp_404_;
}
else
{
lean_dec_ref(v_a_391_);
return v___x_403_;
}
}
v___jp_404_:
{
uint32_t v___x_405_; uint8_t v___x_406_; 
v___x_405_ = 97;
v___x_406_ = lean_uint32_dec_le(v___x_405_, v_c_399_);
if (v___x_406_ == 0)
{
lean_dec_ref_known(v___x_403_, 2);
goto v___jp_392_;
}
else
{
uint32_t v___x_407_; uint8_t v___x_408_; 
v___x_407_ = 122;
v___x_408_ = lean_uint32_dec_le(v_c_399_, v___x_407_);
if (v___x_408_ == 0)
{
lean_dec_ref_known(v___x_403_, 2);
goto v___jp_392_;
}
else
{
lean_dec_ref(v_a_391_);
return v___x_403_;
}
}
}
}
else
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = lean_box(0);
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v_a_391_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
return v___x_414_;
}
v___jp_392_:
{
lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_393_ = ((lean_object*)(l_Std_Internal_Parsec_String_asciiLetter___closed__1));
v___x_394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_394_, 0, v_a_391_);
lean_ctor_set(v___x_394_, 1, v___x_393_);
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(lean_object* v_s_415_, lean_object* v_it_416_){
_start:
{
lean_object* v___x_420_; uint8_t v_decide_421_; 
v___x_420_ = lean_string_utf8_byte_size(v_s_415_);
v_decide_421_ = lean_nat_dec_eq(v_it_416_, v___x_420_);
if (v_decide_421_ == 0)
{
uint32_t v_c_422_; uint32_t v___x_423_; uint8_t v___x_424_; 
v_c_422_ = lean_string_utf8_get_fast(v_s_415_, v_it_416_);
v___x_423_ = 9;
v___x_424_ = lean_uint32_dec_eq(v_c_422_, v___x_423_);
if (v___x_424_ == 0)
{
uint32_t v___x_425_; uint8_t v___x_426_; 
v___x_425_ = 10;
v___x_426_ = lean_uint32_dec_eq(v_c_422_, v___x_425_);
if (v___x_426_ == 0)
{
uint32_t v___x_427_; uint8_t v___x_428_; 
v___x_427_ = 13;
v___x_428_ = lean_uint32_dec_eq(v_c_422_, v___x_427_);
if (v___x_428_ == 0)
{
uint32_t v___x_429_; uint8_t v___x_430_; 
v___x_429_ = 32;
v___x_430_ = lean_uint32_dec_eq(v_c_422_, v___x_429_);
if (v___x_430_ == 0)
{
return v_it_416_;
}
else
{
goto v___jp_417_;
}
}
else
{
goto v___jp_417_;
}
}
else
{
goto v___jp_417_;
}
}
else
{
goto v___jp_417_;
}
}
else
{
return v_it_416_;
}
v___jp_417_:
{
lean_object* v___x_418_; 
v___x_418_ = lean_string_utf8_next_fast(v_s_415_, v_it_416_);
lean_dec(v_it_416_);
v_it_416_ = v___x_418_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs___boxed(lean_object* v_s_431_, lean_object* v_it_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_s_431_, v_it_432_);
lean_dec_ref(v_s_431_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_ws(lean_object* v_it_434_){
_start:
{
lean_object* v_fst_435_; lean_object* v_snd_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_446_; 
v_fst_435_ = lean_ctor_get(v_it_434_, 0);
v_snd_436_ = lean_ctor_get(v_it_434_, 1);
v_isSharedCheck_446_ = !lean_is_exclusive(v_it_434_);
if (v_isSharedCheck_446_ == 0)
{
v___x_438_ = v_it_434_;
v_isShared_439_ = v_isSharedCheck_446_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_snd_436_);
lean_inc(v_fst_435_);
lean_dec(v_it_434_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_446_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v___x_440_; lean_object* v___x_442_; 
v___x_440_ = l___private_Std_Internal_Parsec_String_0__Std_Internal_Parsec_String_skipWs(v_fst_435_, v_snd_436_);
if (v_isShared_439_ == 0)
{
lean_ctor_set(v___x_438_, 1, v___x_440_);
v___x_442_ = v___x_438_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_fst_435_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v___x_440_);
v___x_442_ = v_reuseFailAlloc_445_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_box(0);
v___x_444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_442_);
lean_ctor_set(v___x_444_, 1, v___x_443_);
return v___x_444_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Parsec_String_take(lean_object* v_n_447_, lean_object* v_it_448_){
_start:
{
lean_object* v_fst_449_; lean_object* v_snd_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v_right_454_; lean_object* v_substr_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v_fst_449_ = lean_ctor_get(v_it_448_, 0);
v_snd_450_ = lean_ctor_get(v_it_448_, 1);
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_string_utf8_byte_size(v_fst_449_);
lean_inc(v_fst_449_);
v___x_453_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_453_, 0, v_fst_449_);
lean_ctor_set(v___x_453_, 1, v___x_451_);
lean_ctor_set(v___x_453_, 2, v___x_452_);
lean_inc(v_n_447_);
lean_inc(v_snd_450_);
v_right_454_ = l_String_Slice_Pos_nextn(v___x_453_, v_snd_450_, v_n_447_);
lean_dec_ref_known(v___x_453_, 3);
v_substr_455_ = lean_string_utf8_extract_fast(v_fst_449_, v_snd_450_, v_right_454_);
v___x_456_ = lean_string_length(v_substr_455_);
v___x_457_ = lean_nat_dec_eq(v___x_456_, v_n_447_);
lean_dec(v_n_447_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; 
lean_dec_ref(v_substr_455_);
lean_dec(v_right_454_);
v___x_458_ = lean_box(0);
v___x_459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_459_, 0, v_it_448_);
lean_ctor_set(v___x_459_, 1, v___x_458_);
return v___x_459_;
}
else
{
lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_467_; 
lean_inc(v_fst_449_);
v_isSharedCheck_467_ = !lean_is_exclusive(v_it_448_);
if (v_isSharedCheck_467_ == 0)
{
lean_object* v_unused_468_; lean_object* v_unused_469_; 
v_unused_468_ = lean_ctor_get(v_it_448_, 1);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_it_448_, 0);
lean_dec(v_unused_469_);
v___x_461_ = v_it_448_;
v_isShared_462_ = v_isSharedCheck_467_;
goto v_resetjp_460_;
}
else
{
lean_dec(v_it_448_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_467_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_464_; 
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 1, v_right_454_);
v___x_464_ = v___x_461_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_fst_449_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_right_454_);
v___x_464_ = v_reuseFailAlloc_466_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
lean_object* v___x_465_; 
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
lean_ctor_set(v___x_465_, 1, v_substr_455_);
return v___x_465_;
}
}
}
}
}
lean_object* runtime_initialize_Std_Internal_Parsec_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_Parsec_String(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_Parsec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_Parsec_String(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_Parsec_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Slice_Pattern(uint8_t builtin);
lean_object* initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_Parsec_String(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_Parsec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Parsec_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_Parsec_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_Parsec_String(builtin);
}
#ifdef __cplusplus
}
#endif
