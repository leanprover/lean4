// Lean compiler output
// Module: Init.Data.ToString.Name
// Imports: public import Init.Data.String.Substring import Init.Data.String.TakeDrop import Init.Data.String.Search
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
lean_object* l_Lean_isIdEndEscape___boxed(lean_object*);
extern uint32_t l_Lean_idEndEscape;
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
extern uint32_t l_Lean_idBeginEscape;
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_isLetterLike(uint32_t);
uint8_t l_Lean_isSubScriptAlnum(uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Substring_Raw_nextn(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(lean_object*);
lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_isIdRest___boxed(lean_object*);
lean_object* l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Name_isInaccessibleUserName(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_getRoot(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_String_Slice_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3;
static const lean_closure_object l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_isIdRest___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__4_value;
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__0 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__0_value;
static lean_once_cell_t l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1;
static lean_once_cell_t l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2;
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape___boxed(lean_object*);
static const lean_closure_object l_Lean_Name_escapePart___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_isIdEndEscape___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Name_escapePart___lam__0___closed__0 = (const lean_object*)&l_Lean_Name_escapePart___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Name_escapePart___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Name_escapePart___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Name_escapePart___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Name_escapePart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_escapePart___lam__0, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Name_escapePart___closed__0 = (const lean_object*)&l_Lean_Name_escapePart___closed__0_value;
static const lean_closure_object l_Lean_Name_escapePart___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Name_escapePart___lam__0___closed__0_value)} };
static const lean_object* l_Lean_Name_escapePart___closed__1 = (const lean_object*)&l_Lean_Name_escapePart___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Name_escapePart(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Name_escapePart___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_toStringWithSep___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___lam__0___boxed(lean_object*);
static const lean_string_object l_Lean_Name_toStringWithSep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Lean_Name_toStringWithSep___closed__0 = (const lean_object*)&l_Lean_Name_toStringWithSep___closed__0_value;
static const lean_closure_object l_Lean_Name_toStringWithSep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_toStringWithSep___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Name_toStringWithSep___closed__1 = (const lean_object*)&l_Lean_Name_toStringWithSep___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__0 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__0_value;
static const lean_ctor_object l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__0_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__1 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__1_value;
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__2 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__2_value;
static const lean_string_object l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__3 = (const lean_object*)&l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__3_value;
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___boxed(lean_object*);
static const lean_string_object l_Lean_Name_toStringWithToken___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Name_toStringWithToken___closed__0 = (const lean_object*)&l_Lean_Name_toStringWithToken___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Name_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_instToString___lam__0(lean_object*);
static const lean_closure_object l_Lean_Name_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Name_instToString___closed__0 = (const lean_object*)&l_Lean_Name_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Name_instToString = (const lean_object*)&l_Lean_Name_instToString___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(lean_object* v_s_1_, lean_object* v_i_2_){
_start:
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = lean_string_utf8_byte_size(v_s_1_);
v___x_8_ = lean_nat_dec_lt(v_i_2_, v___x_7_);
if (v___x_8_ == 0)
{
uint8_t v___x_9_; 
lean_dec(v_i_2_);
v___x_9_ = 1;
return v___x_9_;
}
else
{
uint8_t v_c_10_; uint8_t v___x_30_; uint8_t v___x_31_; 
lean_inc(v_i_2_);
v_c_10_ = lean_string_get_byte_fast(v_s_1_, v_i_2_);
v___x_30_ = 97;
v___x_31_ = lean_uint8_dec_le(v___x_30_, v_c_10_);
if (v___x_31_ == 0)
{
goto v___jp_25_;
}
else
{
uint8_t v___x_32_; uint8_t v___x_33_; 
v___x_32_ = 122;
v___x_33_ = lean_uint8_dec_le(v_c_10_, v___x_32_);
if (v___x_33_ == 0)
{
goto v___jp_25_;
}
else
{
goto v___jp_3_;
}
}
v___jp_11_:
{
uint8_t v___x_12_; uint8_t v___x_13_; 
v___x_12_ = 95;
v___x_13_ = lean_uint8_dec_eq(v_c_10_, v___x_12_);
if (v___x_13_ == 0)
{
uint8_t v___x_14_; uint8_t v___x_15_; 
v___x_14_ = 39;
v___x_15_ = lean_uint8_dec_eq(v_c_10_, v___x_14_);
if (v___x_15_ == 0)
{
uint8_t v___x_16_; uint8_t v___x_17_; 
v___x_16_ = 33;
v___x_17_ = lean_uint8_dec_eq(v_c_10_, v___x_16_);
if (v___x_17_ == 0)
{
uint8_t v___x_18_; uint8_t v___x_19_; 
v___x_18_ = 63;
v___x_19_ = lean_uint8_dec_eq(v_c_10_, v___x_18_);
if (v___x_19_ == 0)
{
lean_dec(v_i_2_);
return v___x_19_;
}
else
{
goto v___jp_3_;
}
}
else
{
goto v___jp_3_;
}
}
else
{
goto v___jp_3_;
}
}
else
{
goto v___jp_3_;
}
}
v___jp_20_:
{
uint8_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 48;
v___x_22_ = lean_uint8_dec_le(v___x_21_, v_c_10_);
if (v___x_22_ == 0)
{
goto v___jp_11_;
}
else
{
uint8_t v___x_23_; uint8_t v___x_24_; 
v___x_23_ = 57;
v___x_24_ = lean_uint8_dec_le(v_c_10_, v___x_23_);
if (v___x_24_ == 0)
{
goto v___jp_11_;
}
else
{
goto v___jp_3_;
}
}
}
v___jp_25_:
{
uint8_t v___x_26_; uint8_t v___x_27_; 
v___x_26_ = 65;
v___x_27_ = lean_uint8_dec_le(v___x_26_, v_c_10_);
if (v___x_27_ == 0)
{
goto v___jp_20_;
}
else
{
uint8_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 90;
v___x_29_ = lean_uint8_dec_le(v_c_10_, v___x_28_);
if (v___x_29_ == 0)
{
goto v___jp_20_;
}
else
{
goto v___jp_3_;
}
}
}
}
v___jp_3_:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_unsigned_to_nat(1u);
v___x_5_ = lean_nat_add(v_i_2_, v___x_4_);
lean_dec(v_i_2_);
v_i_2_ = v___x_5_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest___boxed(lean_object* v_s_34_, lean_object* v_i_35_){
_start:
{
uint8_t v_res_36_; lean_object* v_r_37_; 
v_res_36_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_34_, v_i_35_);
lean_dec_ref(v_s_34_);
v_r_37_ = lean_box(v_res_36_);
return v_r_37_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___redArg(lean_object* v_s_38_){
_start:
{
lean_object* v___x_42_; uint8_t v_c_43_; uint8_t v___x_52_; uint8_t v___x_53_; 
v___x_42_ = lean_unsigned_to_nat(0u);
v_c_43_ = lean_string_get_byte_fast(v_s_38_, v___x_42_);
v___x_52_ = 97;
v___x_53_ = lean_uint8_dec_le(v___x_52_, v_c_43_);
if (v___x_53_ == 0)
{
goto v___jp_47_;
}
else
{
uint8_t v___x_54_; uint8_t v___x_55_; 
v___x_54_ = 122;
v___x_55_ = lean_uint8_dec_le(v_c_43_, v___x_54_);
if (v___x_55_ == 0)
{
goto v___jp_47_;
}
else
{
goto v___jp_39_;
}
}
v___jp_39_:
{
lean_object* v___x_40_; uint8_t v___x_41_; 
v___x_40_ = lean_unsigned_to_nat(1u);
v___x_41_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_38_, v___x_40_);
return v___x_41_;
}
v___jp_44_:
{
uint8_t v___x_45_; uint8_t v___x_46_; 
v___x_45_ = 95;
v___x_46_ = lean_uint8_dec_eq(v_c_43_, v___x_45_);
if (v___x_46_ == 0)
{
return v___x_46_;
}
else
{
goto v___jp_39_;
}
}
v___jp_47_:
{
uint8_t v___x_48_; uint8_t v___x_49_; 
v___x_48_ = 65;
v___x_49_ = lean_uint8_dec_le(v___x_48_, v_c_43_);
if (v___x_49_ == 0)
{
goto v___jp_44_;
}
else
{
uint8_t v___x_50_; uint8_t v___x_51_; 
v___x_50_ = 90;
v___x_51_ = lean_uint8_dec_le(v_c_43_, v___x_50_);
if (v___x_51_ == 0)
{
goto v___jp_44_;
}
else
{
goto v___jp_39_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___redArg___boxed(lean_object* v_s_56_){
_start:
{
uint8_t v_res_57_; lean_object* v_r_58_; 
v_res_57_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___redArg(v_s_56_);
lean_dec_ref(v_s_56_);
v_r_58_ = lean_box(v_res_57_);
return v_r_58_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii(lean_object* v_s_59_, lean_object* v_h_60_){
_start:
{
lean_object* v___x_64_; uint8_t v_c_65_; uint8_t v___x_74_; uint8_t v___x_75_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v_c_65_ = lean_string_get_byte_fast(v_s_59_, v___x_64_);
v___x_74_ = 97;
v___x_75_ = lean_uint8_dec_le(v___x_74_, v_c_65_);
if (v___x_75_ == 0)
{
goto v___jp_69_;
}
else
{
uint8_t v___x_76_; uint8_t v___x_77_; 
v___x_76_ = 122;
v___x_77_ = lean_uint8_dec_le(v_c_65_, v___x_76_);
if (v___x_77_ == 0)
{
goto v___jp_69_;
}
else
{
goto v___jp_61_;
}
}
v___jp_61_:
{
lean_object* v___x_62_; uint8_t v___x_63_; 
v___x_62_ = lean_unsigned_to_nat(1u);
v___x_63_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_59_, v___x_62_);
return v___x_63_;
}
v___jp_66_:
{
uint8_t v___x_67_; uint8_t v___x_68_; 
v___x_67_ = 95;
v___x_68_ = lean_uint8_dec_eq(v_c_65_, v___x_67_);
if (v___x_68_ == 0)
{
return v___x_68_;
}
else
{
goto v___jp_61_;
}
}
v___jp_69_:
{
uint8_t v___x_70_; uint8_t v___x_71_; 
v___x_70_ = 65;
v___x_71_ = lean_uint8_dec_le(v___x_70_, v_c_65_);
if (v___x_71_ == 0)
{
goto v___jp_66_;
}
else
{
uint8_t v___x_72_; uint8_t v___x_73_; 
v___x_72_ = 90;
v___x_73_ = lean_uint8_dec_le(v_c_65_, v___x_72_);
if (v___x_73_ == 0)
{
goto v___jp_66_;
}
else
{
goto v___jp_61_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii___boxed(lean_object* v_s_78_, lean_object* v_h_79_){
_start:
{
uint8_t v_res_80_; lean_object* v_r_81_; 
v_res_80_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAscii(v_s_78_, v_h_79_);
lean_dec_ref(v_s_78_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
static lean_object* _init_l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_85_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__2));
v___x_86_ = lean_unsigned_to_nat(14u);
v___x_87_ = lean_unsigned_to_nat(22u);
v___x_88_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__1));
v___x_89_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__0));
v___x_90_ = l_mkPanicMessageWithDecl(v___x_89_, v___x_88_, v___x_87_, v___x_86_, v___x_85_);
return v___x_90_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg(lean_object* v_s_92_){
_start:
{
lean_object* v___y_94_; lean_object* v___y_95_; lean_object* v___y_96_; lean_object* v_startInclusive_97_; lean_object* v_endExclusive_98_; lean_object* v___y_104_; lean_object* v___y_105_; lean_object* v___y_106_; uint32_t v___y_124_; uint32_t v___y_129_; uint32_t v___y_135_; lean_object* v___x_149_; uint8_t v_c_150_; uint8_t v___x_159_; uint8_t v___x_160_; 
v___x_149_ = lean_unsigned_to_nat(0u);
v_c_150_ = lean_string_get_byte_fast(v_s_92_, v___x_149_);
v___x_159_ = 97;
v___x_160_ = lean_uint8_dec_le(v___x_159_, v_c_150_);
if (v___x_160_ == 0)
{
goto v___jp_154_;
}
else
{
uint8_t v___x_161_; uint8_t v___x_162_; 
v___x_161_ = 122;
v___x_162_ = lean_uint8_dec_le(v_c_150_, v___x_161_);
if (v___x_162_ == 0)
{
goto v___jp_154_;
}
else
{
goto v___jp_146_;
}
}
v___jp_93_:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v_decide_102_; 
lean_inc_ref(v___y_94_);
v___x_99_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___y_94_);
v___x_100_ = l_String_Slice_Pos_skipWhile___redArg(v___y_96_, v___y_95_, v___x_99_);
lean_dec_ref(v___y_96_);
v___x_101_ = lean_nat_sub(v_endExclusive_98_, v_startInclusive_97_);
lean_dec(v_startInclusive_97_);
lean_dec(v_endExclusive_98_);
v_decide_102_ = lean_nat_dec_eq(v___x_100_, v___x_101_);
lean_dec(v___x_101_);
lean_dec(v___x_100_);
return v_decide_102_;
}
v___jp_103_:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v_startInclusive_109_; lean_object* v_endExclusive_110_; 
v___x_107_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3, &l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3);
v___x_108_ = l_panic___redArg(v___y_105_, v___x_107_);
v_startInclusive_109_ = lean_ctor_get(v___x_108_, 1);
lean_inc(v_startInclusive_109_);
v_endExclusive_110_ = lean_ctor_get(v___x_108_, 2);
lean_inc(v_endExclusive_110_);
v___y_94_ = v___y_104_;
v___y_95_ = v___y_106_;
v___y_96_ = v___x_108_;
v_startInclusive_97_ = v_startInclusive_109_;
v_endExclusive_98_ = v_endExclusive_110_;
goto v___jp_93_;
}
v___jp_111_:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_string_utf8_byte_size(v_s_92_);
lean_inc_ref(v_s_92_);
v___x_114_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_114_, 0, v_s_92_);
lean_ctor_set(v___x_114_, 1, v___x_112_);
lean_ctor_set(v___x_114_, 2, v___x_113_);
v___x_115_ = lean_unsigned_to_nat(1u);
v___x_116_ = l_Substring_Raw_nextn(v___x_114_, v___x_115_, v___x_112_);
lean_dec_ref_known(v___x_114_, 3);
v___x_117_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__4));
v___x_118_ = l_String_instInhabitedSlice;
v___x_119_ = lean_string_is_valid_pos(v_s_92_, v___x_116_);
if (v___x_119_ == 0)
{
lean_dec(v___x_116_);
lean_dec_ref(v_s_92_);
v___y_104_ = v___x_117_;
v___y_105_ = v___x_118_;
v___y_106_ = v___x_112_;
goto v___jp_103_;
}
else
{
uint8_t v___x_120_; 
v___x_120_ = lean_string_is_valid_pos(v_s_92_, v___x_113_);
if (v___x_120_ == 0)
{
lean_dec(v___x_116_);
lean_dec_ref(v_s_92_);
v___y_104_ = v___x_117_;
v___y_105_ = v___x_118_;
v___y_106_ = v___x_112_;
goto v___jp_103_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = lean_nat_dec_le(v___x_116_, v___x_113_);
if (v___x_121_ == 0)
{
lean_dec(v___x_116_);
lean_dec_ref(v_s_92_);
v___y_104_ = v___x_117_;
v___y_105_ = v___x_118_;
v___y_106_ = v___x_112_;
goto v___jp_103_;
}
else
{
lean_object* v___x_122_; 
lean_inc(v___x_116_);
v___x_122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_122_, 0, v_s_92_);
lean_ctor_set(v___x_122_, 1, v___x_116_);
lean_ctor_set(v___x_122_, 2, v___x_113_);
v___y_94_ = v___x_117_;
v___y_95_ = v___x_112_;
v___y_96_ = v___x_122_;
v_startInclusive_97_ = v___x_116_;
v_endExclusive_98_ = v___x_113_;
goto v___jp_93_;
}
}
}
}
v___jp_123_:
{
uint32_t v___x_125_; uint8_t v___x_126_; 
v___x_125_ = 95;
v___x_126_ = lean_uint32_dec_eq(v___y_124_, v___x_125_);
if (v___x_126_ == 0)
{
uint8_t v___x_127_; 
v___x_127_ = l_Lean_isLetterLike(v___y_124_);
if (v___x_127_ == 0)
{
lean_dec_ref(v_s_92_);
return v___x_127_;
}
else
{
goto v___jp_111_;
}
}
else
{
goto v___jp_111_;
}
}
v___jp_128_:
{
uint32_t v___x_130_; uint8_t v___x_131_; 
v___x_130_ = 97;
v___x_131_ = lean_uint32_dec_le(v___x_130_, v___y_129_);
if (v___x_131_ == 0)
{
v___y_124_ = v___y_129_;
goto v___jp_123_;
}
else
{
uint32_t v___x_132_; uint8_t v___x_133_; 
v___x_132_ = 122;
v___x_133_ = lean_uint32_dec_le(v___y_129_, v___x_132_);
if (v___x_133_ == 0)
{
v___y_124_ = v___y_129_;
goto v___jp_123_;
}
else
{
goto v___jp_111_;
}
}
}
v___jp_134_:
{
uint32_t v___x_136_; uint8_t v___x_137_; 
v___x_136_ = 65;
v___x_137_ = lean_uint32_dec_le(v___x_136_, v___y_135_);
if (v___x_137_ == 0)
{
v___y_129_ = v___y_135_;
goto v___jp_128_;
}
else
{
uint32_t v___x_138_; uint8_t v___x_139_; 
v___x_138_ = 90;
v___x_139_ = lean_uint32_dec_le(v___y_135_, v___x_138_);
if (v___x_139_ == 0)
{
v___y_129_ = v___y_135_;
goto v___jp_128_;
}
else
{
goto v___jp_111_;
}
}
}
v___jp_140_:
{
lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v_decide_143_; 
v___x_141_ = lean_unsigned_to_nat(0u);
v___x_142_ = lean_string_utf8_byte_size(v_s_92_);
v_decide_143_ = lean_nat_dec_eq(v___x_141_, v___x_142_);
if (v_decide_143_ == 0)
{
uint32_t v___x_144_; 
v___x_144_ = lean_string_utf8_get_fast(v_s_92_, v___x_141_);
v___y_135_ = v___x_144_;
goto v___jp_134_;
}
else
{
uint32_t v___x_145_; 
v___x_145_ = 65;
v___y_135_ = v___x_145_;
goto v___jp_134_;
}
}
v___jp_146_:
{
lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_147_ = lean_unsigned_to_nat(1u);
v___x_148_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_92_, v___x_147_);
if (v___x_148_ == 0)
{
goto v___jp_140_;
}
else
{
lean_dec_ref(v_s_92_);
return v___x_148_;
}
}
v___jp_151_:
{
uint8_t v___x_152_; uint8_t v___x_153_; 
v___x_152_ = 95;
v___x_153_ = lean_uint8_dec_eq(v_c_150_, v___x_152_);
if (v___x_153_ == 0)
{
goto v___jp_140_;
}
else
{
goto v___jp_146_;
}
}
v___jp_154_:
{
uint8_t v___x_155_; uint8_t v___x_156_; 
v___x_155_ = 65;
v___x_156_ = lean_uint8_dec_le(v___x_155_, v_c_150_);
if (v___x_156_ == 0)
{
goto v___jp_151_;
}
else
{
uint8_t v___x_157_; uint8_t v___x_158_; 
v___x_157_ = 90;
v___x_158_ = lean_uint8_dec_le(v_c_150_, v___x_157_);
if (v___x_158_ == 0)
{
goto v___jp_151_;
}
else
{
goto v___jp_146_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___boxed(lean_object* v_s_163_){
_start:
{
uint8_t v_res_164_; lean_object* v_r_165_; 
v_res_164_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg(v_s_163_);
v_r_165_ = lean_box(v_res_164_);
return v_r_165_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape(lean_object* v_s_166_, lean_object* v_h_167_){
_start:
{
lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v_startInclusive_172_; lean_object* v_endExclusive_173_; lean_object* v___y_179_; lean_object* v___y_180_; lean_object* v___y_181_; uint32_t v___y_199_; uint32_t v___y_204_; uint32_t v___y_210_; lean_object* v___x_224_; uint8_t v_c_225_; uint8_t v___x_234_; uint8_t v___x_235_; 
v___x_224_ = lean_unsigned_to_nat(0u);
v_c_225_ = lean_string_get_byte_fast(v_s_166_, v___x_224_);
v___x_234_ = 97;
v___x_235_ = lean_uint8_dec_le(v___x_234_, v_c_225_);
if (v___x_235_ == 0)
{
goto v___jp_229_;
}
else
{
uint8_t v___x_236_; uint8_t v___x_237_; 
v___x_236_ = 122;
v___x_237_ = lean_uint8_dec_le(v_c_225_, v___x_236_);
if (v___x_237_ == 0)
{
goto v___jp_229_;
}
else
{
goto v___jp_221_;
}
}
v___jp_168_:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; uint8_t v_decide_177_; 
lean_inc_ref(v___y_169_);
v___x_174_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___y_169_);
v___x_175_ = l_String_Slice_Pos_skipWhile___redArg(v___y_171_, v___y_170_, v___x_174_);
lean_dec_ref(v___y_171_);
v___x_176_ = lean_nat_sub(v_endExclusive_173_, v_startInclusive_172_);
lean_dec(v_startInclusive_172_);
lean_dec(v_endExclusive_173_);
v_decide_177_ = lean_nat_dec_eq(v___x_175_, v___x_176_);
lean_dec(v___x_176_);
lean_dec(v___x_175_);
return v_decide_177_;
}
v___jp_178_:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v_startInclusive_184_; lean_object* v_endExclusive_185_; 
v___x_182_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3, &l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3);
v___x_183_ = l_panic___redArg(v___y_180_, v___x_182_);
v_startInclusive_184_ = lean_ctor_get(v___x_183_, 1);
lean_inc(v_startInclusive_184_);
v_endExclusive_185_ = lean_ctor_get(v___x_183_, 2);
lean_inc(v_endExclusive_185_);
v___y_169_ = v___y_179_;
v___y_170_ = v___y_181_;
v___y_171_ = v___x_183_;
v_startInclusive_172_ = v_startInclusive_184_;
v_endExclusive_173_ = v_endExclusive_185_;
goto v___jp_168_;
}
v___jp_186_:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_187_ = lean_unsigned_to_nat(0u);
v___x_188_ = lean_string_utf8_byte_size(v_s_166_);
lean_inc_ref(v_s_166_);
v___x_189_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_189_, 0, v_s_166_);
lean_ctor_set(v___x_189_, 1, v___x_187_);
lean_ctor_set(v___x_189_, 2, v___x_188_);
v___x_190_ = lean_unsigned_to_nat(1u);
v___x_191_ = l_Substring_Raw_nextn(v___x_189_, v___x_190_, v___x_187_);
lean_dec_ref_known(v___x_189_, 3);
v___x_192_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__4));
v___x_193_ = l_String_instInhabitedSlice;
v___x_194_ = lean_string_is_valid_pos(v_s_166_, v___x_191_);
if (v___x_194_ == 0)
{
lean_dec(v___x_191_);
lean_dec_ref(v_s_166_);
v___y_179_ = v___x_192_;
v___y_180_ = v___x_193_;
v___y_181_ = v___x_187_;
goto v___jp_178_;
}
else
{
uint8_t v___x_195_; 
v___x_195_ = lean_string_is_valid_pos(v_s_166_, v___x_188_);
if (v___x_195_ == 0)
{
lean_dec(v___x_191_);
lean_dec_ref(v_s_166_);
v___y_179_ = v___x_192_;
v___y_180_ = v___x_193_;
v___y_181_ = v___x_187_;
goto v___jp_178_;
}
else
{
uint8_t v___x_196_; 
v___x_196_ = lean_nat_dec_le(v___x_191_, v___x_188_);
if (v___x_196_ == 0)
{
lean_dec(v___x_191_);
lean_dec_ref(v_s_166_);
v___y_179_ = v___x_192_;
v___y_180_ = v___x_193_;
v___y_181_ = v___x_187_;
goto v___jp_178_;
}
else
{
lean_object* v___x_197_; 
lean_inc(v___x_191_);
v___x_197_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_197_, 0, v_s_166_);
lean_ctor_set(v___x_197_, 1, v___x_191_);
lean_ctor_set(v___x_197_, 2, v___x_188_);
v___y_169_ = v___x_192_;
v___y_170_ = v___x_187_;
v___y_171_ = v___x_197_;
v_startInclusive_172_ = v___x_191_;
v_endExclusive_173_ = v___x_188_;
goto v___jp_168_;
}
}
}
}
v___jp_198_:
{
uint32_t v___x_200_; uint8_t v___x_201_; 
v___x_200_ = 95;
v___x_201_ = lean_uint32_dec_eq(v___y_199_, v___x_200_);
if (v___x_201_ == 0)
{
uint8_t v___x_202_; 
v___x_202_ = l_Lean_isLetterLike(v___y_199_);
if (v___x_202_ == 0)
{
lean_dec_ref(v_s_166_);
return v___x_202_;
}
else
{
goto v___jp_186_;
}
}
else
{
goto v___jp_186_;
}
}
v___jp_203_:
{
uint32_t v___x_205_; uint8_t v___x_206_; 
v___x_205_ = 97;
v___x_206_ = lean_uint32_dec_le(v___x_205_, v___y_204_);
if (v___x_206_ == 0)
{
v___y_199_ = v___y_204_;
goto v___jp_198_;
}
else
{
uint32_t v___x_207_; uint8_t v___x_208_; 
v___x_207_ = 122;
v___x_208_ = lean_uint32_dec_le(v___y_204_, v___x_207_);
if (v___x_208_ == 0)
{
v___y_199_ = v___y_204_;
goto v___jp_198_;
}
else
{
goto v___jp_186_;
}
}
}
v___jp_209_:
{
uint32_t v___x_211_; uint8_t v___x_212_; 
v___x_211_ = 65;
v___x_212_ = lean_uint32_dec_le(v___x_211_, v___y_210_);
if (v___x_212_ == 0)
{
v___y_204_ = v___y_210_;
goto v___jp_203_;
}
else
{
uint32_t v___x_213_; uint8_t v___x_214_; 
v___x_213_ = 90;
v___x_214_ = lean_uint32_dec_le(v___y_210_, v___x_213_);
if (v___x_214_ == 0)
{
v___y_204_ = v___y_210_;
goto v___jp_203_;
}
else
{
goto v___jp_186_;
}
}
}
v___jp_215_:
{
lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v_decide_218_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = lean_string_utf8_byte_size(v_s_166_);
v_decide_218_ = lean_nat_dec_eq(v___x_216_, v___x_217_);
if (v_decide_218_ == 0)
{
uint32_t v___x_219_; 
v___x_219_ = lean_string_utf8_get_fast(v_s_166_, v___x_216_);
v___y_210_ = v___x_219_;
goto v___jp_209_;
}
else
{
uint32_t v___x_220_; 
v___x_220_ = 65;
v___y_210_ = v___x_220_;
goto v___jp_209_;
}
}
v___jp_221_:
{
lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_222_ = lean_unsigned_to_nat(1u);
v___x_223_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_166_, v___x_222_);
if (v___x_223_ == 0)
{
goto v___jp_215_;
}
else
{
lean_dec_ref(v_s_166_);
return v___x_223_;
}
}
v___jp_226_:
{
uint8_t v___x_227_; uint8_t v___x_228_; 
v___x_227_ = 95;
v___x_228_ = lean_uint8_dec_eq(v_c_225_, v___x_227_);
if (v___x_228_ == 0)
{
goto v___jp_215_;
}
else
{
goto v___jp_221_;
}
}
v___jp_229_:
{
uint8_t v___x_230_; uint8_t v___x_231_; 
v___x_230_ = 65;
v___x_231_ = lean_uint8_dec_le(v___x_230_, v_c_225_);
if (v___x_231_ == 0)
{
goto v___jp_226_;
}
else
{
uint8_t v___x_232_; uint8_t v___x_233_; 
v___x_232_ = 90;
v___x_233_ = lean_uint8_dec_le(v_c_225_, v___x_232_);
if (v___x_233_ == 0)
{
goto v___jp_226_;
}
else
{
goto v___jp_221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___boxed(lean_object* v_s_238_, lean_object* v_h_239_){
_start:
{
uint8_t v_res_240_; lean_object* v_r_241_; 
v_res_240_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape(v_s_238_, v_h_239_);
v_r_241_ = lean_box(v_res_240_);
return v_r_241_;
}
}
static lean_object* _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1(void){
_start:
{
uint32_t v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_243_ = l_Lean_idBeginEscape;
v___x_244_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__0));
v___x_245_ = lean_string_push(v___x_244_, v___x_243_);
return v___x_245_;
}
}
static lean_object* _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2(void){
_start:
{
uint32_t v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = l_Lean_idEndEscape;
v___x_247_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__0));
v___x_248_ = lean_string_push(v___x_247_, v___x_246_);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape(lean_object* v_s_249_){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_250_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1);
v___x_251_ = lean_string_append(v___x_250_, v_s_249_);
v___x_252_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2);
v___x_253_ = lean_string_append(v___x_251_, v___x_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_escape___boxed(lean_object* v_s_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l___private_Init_Data_ToString_Name_0__Lean_Name_escape(v_s_254_);
lean_dec_ref(v_s_254_);
return v_res_255_;
}
}
static lean_object* _init_l_Lean_Name_escapePart___lam__0___closed__1(void){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = ((lean_object*)(l_Lean_Name_escapePart___lam__0___closed__0));
v___x_258_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___x_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_escapePart___lam__0(lean_object* v_s_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = lean_obj_once(&l_Lean_Name_escapePart___lam__0___closed__1, &l_Lean_Name_escapePart___lam__0___closed__1_once, _init_l_Lean_Name_escapePart___lam__0___closed__1);
v___x_267_ = l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(v_s_259_, v___x_266_, v___y_260_, lean_box(0), lean_box(0), v___y_263_, v___y_264_, v___y_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_escapePart(lean_object* v_s_271_, uint8_t v_force_272_){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = lean_string_utf8_byte_size(v_s_271_);
v___x_275_ = lean_nat_dec_lt(v___x_273_, v___x_274_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_276_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1);
v___x_277_ = lean_string_append(v___x_276_, v_s_271_);
lean_dec_ref(v_s_271_);
v___x_278_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2);
v___x_279_ = lean_string_append(v___x_277_, v___x_278_);
v___x_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
return v___x_280_;
}
else
{
lean_object* v___f_281_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; lean_object* v_startInclusive_296_; lean_object* v_endExclusive_297_; lean_object* v___y_304_; lean_object* v___y_305_; lean_object* v___y_306_; uint32_t v___y_322_; uint32_t v___y_327_; uint32_t v___y_333_; 
v___f_281_ = ((lean_object*)(l_Lean_Name_escapePart___closed__0));
if (v_force_272_ == 0)
{
uint8_t v_c_346_; uint8_t v___x_355_; uint8_t v___x_356_; 
v_c_346_ = lean_string_get_byte_fast(v_s_271_, v___x_273_);
v___x_355_ = 97;
v___x_356_ = lean_uint8_dec_le(v___x_355_, v_c_346_);
if (v___x_356_ == 0)
{
goto v___jp_350_;
}
else
{
uint8_t v___x_357_; uint8_t v___x_358_; 
v___x_357_ = 122;
v___x_358_ = lean_uint8_dec_le(v_c_346_, v___x_357_);
if (v___x_358_ == 0)
{
goto v___jp_350_;
}
else
{
goto v___jp_342_;
}
}
v___jp_347_:
{
uint8_t v___x_348_; uint8_t v___x_349_; 
v___x_348_ = 95;
v___x_349_ = lean_uint8_dec_eq(v_c_346_, v___x_348_);
if (v___x_349_ == 0)
{
goto v___jp_338_;
}
else
{
goto v___jp_342_;
}
}
v___jp_350_:
{
uint8_t v___x_351_; uint8_t v___x_352_; 
v___x_351_ = 65;
v___x_352_ = lean_uint8_dec_le(v___x_351_, v_c_346_);
if (v___x_352_ == 0)
{
goto v___jp_347_;
}
else
{
uint8_t v___x_353_; uint8_t v___x_354_; 
v___x_353_ = 90;
v___x_354_ = lean_uint8_dec_le(v_c_346_, v___x_353_);
if (v___x_354_ == 0)
{
goto v___jp_347_;
}
else
{
goto v___jp_342_;
}
}
}
}
else
{
goto v___jp_282_;
}
v___jp_282_:
{
lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_283_ = ((lean_object*)(l_Lean_Name_escapePart___closed__1));
lean_inc_ref(v_s_271_);
v___x_284_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_284_, 0, v_s_271_);
lean_ctor_set(v___x_284_, 1, v___x_273_);
lean_ctor_set(v___x_284_, 2, v___x_274_);
v___x_285_ = l_String_Slice_contains___redArg(v___f_281_, v___x_284_, v___x_283_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_286_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1);
v___x_287_ = lean_string_append(v___x_286_, v_s_271_);
lean_dec_ref(v_s_271_);
v___x_288_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2);
v___x_289_ = lean_string_append(v___x_287_, v___x_288_);
v___x_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
return v___x_290_;
}
else
{
lean_object* v___x_291_; 
lean_dec_ref(v_s_271_);
v___x_291_ = lean_box(0);
return v___x_291_;
}
}
v___jp_292_:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v_decide_301_; 
lean_inc_ref(v___y_294_);
v___x_298_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___y_294_);
v___x_299_ = l_String_Slice_Pos_skipWhile___redArg(v___y_295_, v___y_293_, v___x_298_);
lean_dec_ref(v___y_295_);
v___x_300_ = lean_nat_sub(v_endExclusive_297_, v_startInclusive_296_);
lean_dec(v_startInclusive_296_);
lean_dec(v_endExclusive_297_);
v_decide_301_ = lean_nat_dec_eq(v___x_299_, v___x_300_);
lean_dec(v___x_300_);
lean_dec(v___x_299_);
if (v_decide_301_ == 0)
{
goto v___jp_282_;
}
else
{
lean_object* v___x_302_; 
v___x_302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_302_, 0, v_s_271_);
return v___x_302_;
}
}
v___jp_303_:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v_startInclusive_309_; lean_object* v_endExclusive_310_; 
v___x_307_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3, &l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3);
v___x_308_ = l_panic___redArg(v___y_306_, v___x_307_);
v_startInclusive_309_ = lean_ctor_get(v___x_308_, 1);
lean_inc(v_startInclusive_309_);
v_endExclusive_310_ = lean_ctor_get(v___x_308_, 2);
lean_inc(v_endExclusive_310_);
v___y_293_ = v___y_304_;
v___y_294_ = v___y_305_;
v___y_295_ = v___x_308_;
v_startInclusive_296_ = v_startInclusive_309_;
v_endExclusive_297_ = v_endExclusive_310_;
goto v___jp_292_;
}
v___jp_311_:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v___x_317_; 
lean_inc_ref(v_s_271_);
v___x_312_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_312_, 0, v_s_271_);
lean_ctor_set(v___x_312_, 1, v___x_273_);
lean_ctor_set(v___x_312_, 2, v___x_274_);
v___x_313_ = lean_unsigned_to_nat(1u);
v___x_314_ = l_Substring_Raw_nextn(v___x_312_, v___x_313_, v___x_273_);
lean_dec_ref_known(v___x_312_, 3);
v___x_315_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__4));
v___x_316_ = l_String_instInhabitedSlice;
v___x_317_ = lean_string_is_valid_pos(v_s_271_, v___x_314_);
if (v___x_317_ == 0)
{
lean_dec(v___x_314_);
v___y_304_ = v___x_273_;
v___y_305_ = v___x_315_;
v___y_306_ = v___x_316_;
goto v___jp_303_;
}
else
{
uint8_t v___x_318_; 
v___x_318_ = lean_string_is_valid_pos(v_s_271_, v___x_274_);
if (v___x_318_ == 0)
{
lean_dec(v___x_314_);
v___y_304_ = v___x_273_;
v___y_305_ = v___x_315_;
v___y_306_ = v___x_316_;
goto v___jp_303_;
}
else
{
uint8_t v___x_319_; 
v___x_319_ = lean_nat_dec_le(v___x_314_, v___x_274_);
if (v___x_319_ == 0)
{
lean_dec(v___x_314_);
v___y_304_ = v___x_273_;
v___y_305_ = v___x_315_;
v___y_306_ = v___x_316_;
goto v___jp_303_;
}
else
{
lean_object* v___x_320_; 
lean_inc(v___x_314_);
lean_inc_ref(v_s_271_);
v___x_320_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_320_, 0, v_s_271_);
lean_ctor_set(v___x_320_, 1, v___x_314_);
lean_ctor_set(v___x_320_, 2, v___x_274_);
v___y_293_ = v___x_273_;
v___y_294_ = v___x_315_;
v___y_295_ = v___x_320_;
v_startInclusive_296_ = v___x_314_;
v_endExclusive_297_ = v___x_274_;
goto v___jp_292_;
}
}
}
}
v___jp_321_:
{
uint32_t v___x_323_; uint8_t v___x_324_; 
v___x_323_ = 95;
v___x_324_ = lean_uint32_dec_eq(v___y_322_, v___x_323_);
if (v___x_324_ == 0)
{
uint8_t v___x_325_; 
v___x_325_ = l_Lean_isLetterLike(v___y_322_);
if (v___x_325_ == 0)
{
goto v___jp_282_;
}
else
{
goto v___jp_311_;
}
}
else
{
goto v___jp_311_;
}
}
v___jp_326_:
{
uint32_t v___x_328_; uint8_t v___x_329_; 
v___x_328_ = 97;
v___x_329_ = lean_uint32_dec_le(v___x_328_, v___y_327_);
if (v___x_329_ == 0)
{
v___y_322_ = v___y_327_;
goto v___jp_321_;
}
else
{
uint32_t v___x_330_; uint8_t v___x_331_; 
v___x_330_ = 122;
v___x_331_ = lean_uint32_dec_le(v___y_327_, v___x_330_);
if (v___x_331_ == 0)
{
v___y_322_ = v___y_327_;
goto v___jp_321_;
}
else
{
goto v___jp_311_;
}
}
}
v___jp_332_:
{
uint32_t v___x_334_; uint8_t v___x_335_; 
v___x_334_ = 65;
v___x_335_ = lean_uint32_dec_le(v___x_334_, v___y_333_);
if (v___x_335_ == 0)
{
v___y_327_ = v___y_333_;
goto v___jp_326_;
}
else
{
uint32_t v___x_336_; uint8_t v___x_337_; 
v___x_336_ = 90;
v___x_337_ = lean_uint32_dec_le(v___y_333_, v___x_336_);
if (v___x_337_ == 0)
{
v___y_327_ = v___y_333_;
goto v___jp_326_;
}
else
{
goto v___jp_311_;
}
}
}
v___jp_338_:
{
uint8_t v_decide_339_; 
v_decide_339_ = lean_nat_dec_eq(v___x_273_, v___x_274_);
if (v_decide_339_ == 0)
{
uint32_t v___x_340_; 
v___x_340_ = lean_string_utf8_get_fast(v_s_271_, v___x_273_);
v___y_333_ = v___x_340_;
goto v___jp_332_;
}
else
{
uint32_t v___x_341_; 
v___x_341_ = 65;
v___y_333_ = v___x_341_;
goto v___jp_332_;
}
}
v___jp_342_:
{
lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_343_ = lean_unsigned_to_nat(1u);
v___x_344_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_271_, v___x_343_);
if (v___x_344_ == 0)
{
goto v___jp_338_;
}
else
{
lean_object* v___x_345_; 
v___x_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_345_, 0, v_s_271_);
return v___x_345_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_escapePart___boxed(lean_object* v_s_359_, lean_object* v_force_360_){
_start:
{
uint8_t v_force_boxed_361_; lean_object* v_res_362_; 
v_force_boxed_361_ = lean_unbox(v_force_360_);
v_res_362_ = l_Lean_Name_escapePart(v_s_359_, v_force_boxed_361_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__2(lean_object* v_msg_363_){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = l_String_instInhabitedSlice;
v___x_365_ = lean_panic_fn_borrowed(v___x_364_, v_msg_363_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__1(lean_object* v_s_366_, lean_object* v_pos_367_){
_start:
{
lean_object* v_str_368_; lean_object* v_startInclusive_369_; lean_object* v_endExclusive_370_; lean_object* v___x_371_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v_decide_382_; 
v_str_368_ = lean_ctor_get(v_s_366_, 0);
v_startInclusive_369_ = lean_ctor_get(v_s_366_, 1);
v_endExclusive_370_ = lean_ctor_get(v_s_366_, 2);
v___x_371_ = lean_nat_add(v_startInclusive_369_, v_pos_367_);
v___x_380_ = lean_unsigned_to_nat(0u);
v___x_381_ = lean_nat_sub(v_endExclusive_370_, v___x_371_);
v_decide_382_ = lean_nat_dec_eq(v___x_380_, v___x_381_);
lean_dec(v___x_381_);
if (v_decide_382_ == 0)
{
uint32_t v___x_383_; uint32_t v___x_405_; uint8_t v___x_406_; 
v___x_383_ = lean_string_utf8_get_fast(v_str_368_, v___x_371_);
v___x_405_ = 65;
v___x_406_ = lean_uint32_dec_le(v___x_405_, v___x_383_);
if (v___x_406_ == 0)
{
goto v___jp_400_;
}
else
{
uint32_t v___x_407_; uint8_t v___x_408_; 
v___x_407_ = 90;
v___x_408_ = lean_uint32_dec_le(v___x_383_, v___x_407_);
if (v___x_408_ == 0)
{
goto v___jp_400_;
}
else
{
goto v___jp_372_;
}
}
v___jp_384_:
{
uint32_t v___x_385_; uint8_t v___x_386_; 
v___x_385_ = 95;
v___x_386_ = lean_uint32_dec_eq(v___x_383_, v___x_385_);
if (v___x_386_ == 0)
{
uint32_t v___x_387_; uint8_t v___x_388_; 
v___x_387_ = 39;
v___x_388_ = lean_uint32_dec_eq(v___x_383_, v___x_387_);
if (v___x_388_ == 0)
{
uint32_t v___x_389_; uint8_t v___x_390_; 
v___x_389_ = 33;
v___x_390_ = lean_uint32_dec_eq(v___x_383_, v___x_389_);
if (v___x_390_ == 0)
{
uint32_t v___x_391_; uint8_t v___x_392_; 
v___x_391_ = 63;
v___x_392_ = lean_uint32_dec_eq(v___x_383_, v___x_391_);
if (v___x_392_ == 0)
{
uint8_t v___x_393_; 
v___x_393_ = l_Lean_isLetterLike(v___x_383_);
if (v___x_393_ == 0)
{
uint8_t v___x_394_; 
v___x_394_ = l_Lean_isSubScriptAlnum(v___x_383_);
if (v___x_394_ == 0)
{
lean_dec(v___x_371_);
return v_pos_367_;
}
else
{
goto v___jp_372_;
}
}
else
{
goto v___jp_372_;
}
}
else
{
goto v___jp_372_;
}
}
else
{
goto v___jp_372_;
}
}
else
{
goto v___jp_372_;
}
}
else
{
goto v___jp_372_;
}
}
v___jp_395_:
{
uint32_t v___x_396_; uint8_t v___x_397_; 
v___x_396_ = 48;
v___x_397_ = lean_uint32_dec_le(v___x_396_, v___x_383_);
if (v___x_397_ == 0)
{
goto v___jp_384_;
}
else
{
uint32_t v___x_398_; uint8_t v___x_399_; 
v___x_398_ = 57;
v___x_399_ = lean_uint32_dec_le(v___x_383_, v___x_398_);
if (v___x_399_ == 0)
{
goto v___jp_384_;
}
else
{
goto v___jp_372_;
}
}
}
v___jp_400_:
{
uint32_t v___x_401_; uint8_t v___x_402_; 
v___x_401_ = 97;
v___x_402_ = lean_uint32_dec_le(v___x_401_, v___x_383_);
if (v___x_402_ == 0)
{
goto v___jp_395_;
}
else
{
uint32_t v___x_403_; uint8_t v___x_404_; 
v___x_403_ = 122;
v___x_404_ = lean_uint32_dec_le(v___x_383_, v___x_403_);
if (v___x_404_ == 0)
{
goto v___jp_395_;
}
else
{
goto v___jp_372_;
}
}
}
}
else
{
lean_dec(v___x_371_);
return v_pos_367_;
}
v___jp_372_:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_373_ = lean_string_utf8_next_fast(v_str_368_, v___x_371_);
v___x_374_ = lean_nat_sub(v___x_373_, v___x_371_);
lean_dec(v___x_371_);
v___x_375_ = lean_nat_add(v_pos_367_, v___x_374_);
lean_dec(v___x_374_);
v___x_376_ = lean_unsigned_to_nat(1u);
v___x_377_ = lean_nat_add(v_pos_367_, v___x_376_);
v___x_378_ = lean_nat_dec_le(v___x_377_, v___x_375_);
lean_dec(v___x_377_);
if (v___x_378_ == 0)
{
lean_dec(v___x_375_);
return v_pos_367_;
}
else
{
lean_dec(v_pos_367_);
v_pos_367_ = v___x_375_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__1___boxed(lean_object* v_s_409_, lean_object* v_pos_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_String_Slice_Pos_skipWhile___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__1(v_s_409_, v_pos_410_);
lean_dec_ref(v_s_409_);
return v_res_411_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg(lean_object* v_s_412_, lean_object* v_a_413_, uint8_t v_b_414_){
_start:
{
lean_object* v_str_415_; lean_object* v_startInclusive_416_; lean_object* v_endExclusive_417_; lean_object* v___x_418_; uint8_t v_decide_419_; 
v_str_415_ = lean_ctor_get(v_s_412_, 0);
v_startInclusive_416_ = lean_ctor_get(v_s_412_, 1);
v_endExclusive_417_ = lean_ctor_get(v_s_412_, 2);
v___x_418_ = lean_nat_sub(v_endExclusive_417_, v_startInclusive_416_);
v_decide_419_ = lean_nat_dec_eq(v_a_413_, v___x_418_);
lean_dec(v___x_418_);
if (v_decide_419_ == 0)
{
lean_object* v___x_420_; uint32_t v___x_421_; uint32_t v___x_422_; uint8_t v___x_423_; 
v___x_420_ = lean_nat_add(v_startInclusive_416_, v_a_413_);
lean_dec(v_a_413_);
v___x_421_ = lean_string_utf8_get_fast(v_str_415_, v___x_420_);
v___x_422_ = l_Lean_idEndEscape;
v___x_423_ = lean_uint32_dec_eq(v___x_421_, v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = lean_string_utf8_next_fast(v_str_415_, v___x_420_);
lean_dec(v___x_420_);
v___x_425_ = lean_nat_sub(v___x_424_, v_startInclusive_416_);
v_a_413_ = v___x_425_;
v_b_414_ = v___x_423_;
goto _start;
}
else
{
lean_dec(v___x_420_);
return v___x_423_;
}
}
else
{
lean_dec(v_a_413_);
return v_b_414_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg___boxed(lean_object* v_s_427_, lean_object* v_a_428_, lean_object* v_b_429_){
_start:
{
uint8_t v_b_boxed_430_; uint8_t v_res_431_; lean_object* v_r_432_; 
v_b_boxed_430_ = lean_unbox(v_b_429_);
v_res_431_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg(v_s_427_, v_a_428_, v_b_boxed_430_);
lean_dec_ref(v_s_427_);
v_r_432_ = lean_box(v_res_431_);
return v_r_432_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0(lean_object* v_s_433_){
_start:
{
lean_object* v_searcher_434_; uint8_t v___x_435_; uint8_t v___x_436_; 
v_searcher_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = 0;
v___x_436_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg(v_s_433_, v_searcher_434_, v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0___boxed(lean_object* v_s_437_){
_start:
{
uint8_t v_res_438_; lean_object* v_r_439_; 
v_res_438_ = l_String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0(v_s_437_);
lean_dec_ref(v_s_437_);
v_r_439_ = lean_box(v_res_438_);
return v_r_439_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(uint8_t v_escape_440_, lean_object* v_s_441_, uint8_t v_force_442_){
_start:
{
lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v_startInclusive_455_; lean_object* v_endExclusive_456_; lean_object* v___y_461_; uint32_t v___y_477_; uint32_t v___y_482_; uint32_t v___y_488_; 
if (v_escape_440_ == 0)
{
return v_s_441_;
}
else
{
lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_string_utf8_byte_size(v_s_441_);
v___x_504_ = lean_nat_dec_lt(v___x_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_505_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1);
v___x_506_ = lean_string_append(v___x_505_, v_s_441_);
lean_dec_ref(v_s_441_);
v___x_507_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2);
v___x_508_ = lean_string_append(v___x_506_, v___x_507_);
return v___x_508_;
}
else
{
if (v_force_442_ == 0)
{
uint8_t v_c_509_; uint8_t v___x_518_; uint8_t v___x_519_; 
v_c_509_ = lean_string_get_byte_fast(v_s_441_, v___x_502_);
v___x_518_ = 97;
v___x_519_ = lean_uint8_dec_le(v___x_518_, v_c_509_);
if (v___x_519_ == 0)
{
goto v___jp_513_;
}
else
{
uint8_t v___x_520_; uint8_t v___x_521_; 
v___x_520_ = 122;
v___x_521_ = lean_uint8_dec_le(v_c_509_, v___x_520_);
if (v___x_521_ == 0)
{
goto v___jp_513_;
}
else
{
goto v___jp_499_;
}
}
v___jp_510_:
{
uint8_t v___x_511_; uint8_t v___x_512_; 
v___x_511_ = 95;
v___x_512_ = lean_uint8_dec_eq(v_c_509_, v___x_511_);
if (v___x_512_ == 0)
{
goto v___jp_493_;
}
else
{
goto v___jp_499_;
}
}
v___jp_513_:
{
uint8_t v___x_514_; uint8_t v___x_515_; 
v___x_514_ = 65;
v___x_515_ = lean_uint8_dec_le(v___x_514_, v_c_509_);
if (v___x_515_ == 0)
{
goto v___jp_510_;
}
else
{
uint8_t v___x_516_; uint8_t v___x_517_; 
v___x_516_ = 90;
v___x_517_ = lean_uint8_dec_le(v_c_509_, v___x_516_);
if (v___x_517_ == 0)
{
goto v___jp_510_;
}
else
{
goto v___jp_499_;
}
}
}
}
else
{
goto v___jp_443_;
}
}
}
v___jp_443_:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_444_ = lean_unsigned_to_nat(0u);
v___x_445_ = lean_string_utf8_byte_size(v_s_441_);
lean_inc_ref(v_s_441_);
v___x_446_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_446_, 0, v_s_441_);
lean_ctor_set(v___x_446_, 1, v___x_444_);
lean_ctor_set(v___x_446_, 2, v___x_445_);
v___x_447_ = l_String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0(v___x_446_);
lean_dec_ref_known(v___x_446_, 3);
if (v___x_447_ == 0)
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_448_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__1);
v___x_449_ = lean_string_append(v___x_448_, v_s_441_);
lean_dec_ref(v_s_441_);
v___x_450_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2, &l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_escape___closed__2);
v___x_451_ = lean_string_append(v___x_449_, v___x_450_);
return v___x_451_;
}
else
{
return v_s_441_;
}
}
v___jp_452_:
{
lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v_decide_459_; 
v___x_457_ = l_String_Slice_Pos_skipWhile___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__1(v___y_454_, v___y_453_);
lean_dec_ref(v___y_454_);
v___x_458_ = lean_nat_sub(v_endExclusive_456_, v_startInclusive_455_);
lean_dec(v_startInclusive_455_);
lean_dec(v_endExclusive_456_);
v_decide_459_ = lean_nat_dec_eq(v___x_457_, v___x_458_);
lean_dec(v___x_458_);
lean_dec(v___x_457_);
if (v_decide_459_ == 0)
{
goto v___jp_443_;
}
else
{
return v_s_441_;
}
}
v___jp_460_:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v_startInclusive_464_; lean_object* v_endExclusive_465_; 
v___x_462_ = lean_obj_once(&l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3, &l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3_once, _init_l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscape___redArg___closed__3);
v___x_463_ = l_panic___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__2(v___x_462_);
v_startInclusive_464_ = lean_ctor_get(v___x_463_, 1);
lean_inc(v_startInclusive_464_);
v_endExclusive_465_ = lean_ctor_get(v___x_463_, 2);
lean_inc(v_endExclusive_465_);
v___y_453_ = v___y_461_;
v___y_454_ = v___x_463_;
v_startInclusive_455_ = v_startInclusive_464_;
v_endExclusive_456_ = v_endExclusive_465_;
goto v___jp_452_;
}
v___jp_466_:
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_467_ = lean_unsigned_to_nat(0u);
v___x_468_ = lean_string_utf8_byte_size(v_s_441_);
lean_inc_ref(v_s_441_);
v___x_469_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_469_, 0, v_s_441_);
lean_ctor_set(v___x_469_, 1, v___x_467_);
lean_ctor_set(v___x_469_, 2, v___x_468_);
v___x_470_ = lean_unsigned_to_nat(1u);
v___x_471_ = l_Substring_Raw_nextn(v___x_469_, v___x_470_, v___x_467_);
lean_dec_ref_known(v___x_469_, 3);
v___x_472_ = lean_string_is_valid_pos(v_s_441_, v___x_471_);
if (v___x_472_ == 0)
{
lean_dec(v___x_471_);
v___y_461_ = v___x_467_;
goto v___jp_460_;
}
else
{
uint8_t v___x_473_; 
v___x_473_ = lean_string_is_valid_pos(v_s_441_, v___x_468_);
if (v___x_473_ == 0)
{
lean_dec(v___x_471_);
v___y_461_ = v___x_467_;
goto v___jp_460_;
}
else
{
uint8_t v___x_474_; 
v___x_474_ = lean_nat_dec_le(v___x_471_, v___x_468_);
if (v___x_474_ == 0)
{
lean_dec(v___x_471_);
v___y_461_ = v___x_467_;
goto v___jp_460_;
}
else
{
lean_object* v___x_475_; 
lean_inc(v___x_471_);
lean_inc_ref(v_s_441_);
v___x_475_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_475_, 0, v_s_441_);
lean_ctor_set(v___x_475_, 1, v___x_471_);
lean_ctor_set(v___x_475_, 2, v___x_468_);
v___y_453_ = v___x_467_;
v___y_454_ = v___x_475_;
v_startInclusive_455_ = v___x_471_;
v_endExclusive_456_ = v___x_468_;
goto v___jp_452_;
}
}
}
}
v___jp_476_:
{
uint32_t v___x_478_; uint8_t v___x_479_; 
v___x_478_ = 95;
v___x_479_ = lean_uint32_dec_eq(v___y_477_, v___x_478_);
if (v___x_479_ == 0)
{
uint8_t v___x_480_; 
v___x_480_ = l_Lean_isLetterLike(v___y_477_);
if (v___x_480_ == 0)
{
goto v___jp_443_;
}
else
{
goto v___jp_466_;
}
}
else
{
goto v___jp_466_;
}
}
v___jp_481_:
{
uint32_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = 97;
v___x_484_ = lean_uint32_dec_le(v___x_483_, v___y_482_);
if (v___x_484_ == 0)
{
v___y_477_ = v___y_482_;
goto v___jp_476_;
}
else
{
uint32_t v___x_485_; uint8_t v___x_486_; 
v___x_485_ = 122;
v___x_486_ = lean_uint32_dec_le(v___y_482_, v___x_485_);
if (v___x_486_ == 0)
{
v___y_477_ = v___y_482_;
goto v___jp_476_;
}
else
{
goto v___jp_466_;
}
}
}
v___jp_487_:
{
uint32_t v___x_489_; uint8_t v___x_490_; 
v___x_489_ = 65;
v___x_490_ = lean_uint32_dec_le(v___x_489_, v___y_488_);
if (v___x_490_ == 0)
{
v___y_482_ = v___y_488_;
goto v___jp_481_;
}
else
{
uint32_t v___x_491_; uint8_t v___x_492_; 
v___x_491_ = 90;
v___x_492_ = lean_uint32_dec_le(v___y_488_, v___x_491_);
if (v___x_492_ == 0)
{
v___y_482_ = v___y_488_;
goto v___jp_481_;
}
else
{
goto v___jp_466_;
}
}
}
v___jp_493_:
{
lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v_decide_496_; 
v___x_494_ = lean_unsigned_to_nat(0u);
v___x_495_ = lean_string_utf8_byte_size(v_s_441_);
v_decide_496_ = lean_nat_dec_eq(v___x_494_, v___x_495_);
if (v_decide_496_ == 0)
{
uint32_t v___x_497_; 
v___x_497_ = lean_string_utf8_get_fast(v_s_441_, v___x_494_);
v___y_488_ = v___x_497_;
goto v___jp_487_;
}
else
{
uint32_t v___x_498_; 
v___x_498_ = 65;
v___y_488_ = v___x_498_;
goto v___jp_487_;
}
}
v___jp_499_:
{
lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_500_ = lean_unsigned_to_nat(1u);
v___x_501_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v_s_441_, v___x_500_);
if (v___x_501_ == 0)
{
goto v___jp_493_;
}
else
{
return v_s_441_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape___boxed(lean_object* v_escape_522_, lean_object* v_s_523_, lean_object* v_force_524_){
_start:
{
uint8_t v_escape_boxed_525_; uint8_t v_force_boxed_526_; lean_object* v_res_527_; 
v_escape_boxed_525_ = lean_unbox(v_escape_522_);
v_force_boxed_526_ = lean_unbox(v_force_524_);
v_res_527_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(v_escape_boxed_525_, v_s_523_, v_force_boxed_526_);
return v_res_527_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0(lean_object* v_s_528_, lean_object* v_inst_529_, lean_object* v_R_530_, lean_object* v_a_531_, uint8_t v_b_532_, lean_object* v_c_533_){
_start:
{
uint8_t v___x_534_; 
v___x_534_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___redArg(v_s_528_, v_a_531_, v_b_532_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0___boxed(lean_object* v_s_535_, lean_object* v_inst_536_, lean_object* v_R_537_, lean_object* v_a_538_, lean_object* v_b_539_, lean_object* v_c_540_){
_start:
{
uint8_t v_b_boxed_541_; uint8_t v_res_542_; lean_object* v_r_543_; 
v_b_boxed_541_ = lean_unbox(v_b_539_);
v_res_542_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape_spec__0_spec__0(v_s_535_, v_inst_536_, v_R_537_, v_a_538_, v_b_boxed_541_, v_c_540_);
lean_dec_ref(v_s_535_);
v_r_543_ = lean_box(v_res_542_);
return v_r_543_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_toStringWithSep___lam__0(lean_object* v_x_544_){
_start:
{
uint8_t v___x_545_; 
v___x_545_ = 0;
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___lam__0___boxed(lean_object* v_x_546_){
_start:
{
uint8_t v_res_547_; lean_object* v_r_548_; 
v_res_547_ = l_Lean_Name_toStringWithSep___lam__0(v_x_546_);
lean_dec_ref(v_x_546_);
v_r_548_ = lean_box(v_res_547_);
return v_r_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep(lean_object* v_sep_551_, uint8_t v_escape_552_, lean_object* v_n_553_, lean_object* v_isToken_554_){
_start:
{
switch(lean_obj_tag(v_n_553_))
{
case 0:
{
lean_object* v___x_555_; 
lean_dec_ref(v_isToken_554_);
v___x_555_ = ((lean_object*)(l_Lean_Name_toStringWithSep___closed__0));
return v___x_555_;
}
case 1:
{
lean_object* v_pre_556_; lean_object* v_str_557_; 
v_pre_556_ = lean_ctor_get(v_n_553_, 0);
lean_inc(v_pre_556_);
v_str_557_ = lean_ctor_get(v_n_553_, 1);
lean_inc_ref(v_str_557_);
lean_dec_ref_known(v_n_553_, 2);
if (lean_obj_tag(v_pre_556_) == 0)
{
lean_object* v___x_568_; uint8_t v___x_569_; lean_object* v___x_570_; 
lean_inc_ref(v_str_557_);
v___x_568_ = lean_apply_1(v_isToken_554_, v_str_557_);
v___x_569_ = lean_unbox(v___x_568_);
v___x_570_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(v_escape_552_, v_str_557_, v___x_569_);
return v___x_570_;
}
else
{
goto v___jp_558_;
}
v___jp_558_:
{
lean_object* v_r_559_; lean_object* v___x_560_; uint8_t v___x_561_; lean_object* v___x_562_; lean_object* v_r_x27_563_; 
lean_inc_ref(v_isToken_554_);
v_r_559_ = l_Lean_Name_toStringWithSep(v_sep_551_, v_escape_552_, v_pre_556_, v_isToken_554_);
v___x_560_ = lean_string_append(v_r_559_, v_sep_551_);
v___x_561_ = 0;
lean_inc_ref(v_str_557_);
v___x_562_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(v_escape_552_, v_str_557_, v___x_561_);
lean_inc_ref(v___x_560_);
v_r_x27_563_ = lean_string_append(v___x_560_, v___x_562_);
lean_dec_ref(v___x_562_);
if (v_escape_552_ == 0)
{
lean_dec_ref(v___x_560_);
lean_dec_ref(v_str_557_);
lean_dec_ref(v_isToken_554_);
return v_r_x27_563_;
}
else
{
lean_object* v___x_564_; uint8_t v___x_565_; 
lean_inc_ref(v_r_x27_563_);
v___x_564_ = lean_apply_1(v_isToken_554_, v_r_x27_563_);
v___x_565_ = lean_unbox(v___x_564_);
if (v___x_565_ == 0)
{
lean_dec_ref(v___x_560_);
lean_dec_ref(v_str_557_);
return v_r_x27_563_;
}
else
{
lean_object* v___x_566_; lean_object* v___x_567_; 
lean_dec_ref(v_r_x27_563_);
v___x_566_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(v_escape_552_, v_str_557_, v_escape_552_);
v___x_567_ = lean_string_append(v___x_560_, v___x_566_);
lean_dec_ref(v___x_566_);
return v___x_567_;
}
}
}
}
default: 
{
lean_object* v_pre_571_; lean_object* v_i_572_; lean_object* v___f_573_; 
lean_dec_ref(v_isToken_554_);
v_pre_571_ = lean_ctor_get(v_n_553_, 0);
lean_inc(v_pre_571_);
v_i_572_ = lean_ctor_get(v_n_553_, 1);
lean_inc(v_i_572_);
lean_dec_ref_known(v_n_553_, 2);
v___f_573_ = ((lean_object*)(l_Lean_Name_toStringWithSep___closed__1));
if (lean_obj_tag(v_pre_571_) == 0)
{
lean_object* v___x_579_; 
v___x_579_ = l_Nat_reprFast(v_i_572_);
lean_dec(v_i_572_);
return v___x_579_;
}
else
{
goto v___jp_574_;
}
v___jp_574_:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_575_ = l_Lean_Name_toStringWithSep(v_sep_551_, v_escape_552_, v_pre_571_, v___f_573_);
v___x_576_ = lean_string_append(v___x_575_, v_sep_551_);
v___x_577_ = l_Nat_reprFast(v_i_572_);
lean_dec(v_i_572_);
v___x_578_ = lean_string_append(v___x_576_, v___x_577_);
lean_dec_ref(v___x_577_);
return v___x_578_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___boxed(lean_object* v_sep_580_, lean_object* v_escape_581_, lean_object* v_n_582_, lean_object* v_isToken_583_){
_start:
{
uint8_t v_escape_boxed_584_; lean_object* v_res_585_; 
v_escape_boxed_584_ = lean_unbox(v_escape_581_);
v_res_585_ = l_Lean_Name_toStringWithSep(v_sep_580_, v_escape_boxed_584_, v_n_582_, v_isToken_583_);
lean_dec_ref(v_sep_580_);
return v_res_585_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax(lean_object* v_n_591_){
_start:
{
lean_object* v___x_592_; uint8_t v___x_593_; uint8_t v___x_594_; 
v___x_592_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__1));
v___x_593_ = lean_name_eq(v_n_591_, v___x_592_);
v___x_594_ = 1;
if (v___x_593_ == 0)
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_Name_getRoot(v_n_591_);
if (lean_obj_tag(v___x_595_) == 1)
{
lean_object* v_str_596_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v___x_606_; 
v_str_596_ = lean_ctor_get(v___x_595_, 1);
lean_inc_ref(v_str_596_);
lean_dec_ref_known(v___x_595_, 2);
v___x_604_ = lean_string_utf8_byte_size(v_str_596_);
v___x_605_ = lean_unsigned_to_nat(1u);
v___x_606_ = lean_nat_dec_le(v___x_605_, v___x_604_);
if (v___x_606_ == 0)
{
goto v___jp_597_;
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_607_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__3));
v___x_608_ = lean_unsigned_to_nat(0u);
v___x_609_ = lean_string_memcmp(v_str_596_, v___x_607_, v___x_608_, v___x_608_, v___x_605_);
if (v___x_609_ == 0)
{
goto v___jp_597_;
}
else
{
lean_dec_ref(v_str_596_);
return v___x_594_;
}
}
v___jp_597_:
{
lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_598_ = lean_string_utf8_byte_size(v_str_596_);
v___x_599_ = lean_unsigned_to_nat(1u);
v___x_600_ = lean_nat_dec_le(v___x_599_, v___x_598_);
if (v___x_600_ == 0)
{
lean_dec_ref(v_str_596_);
return v___x_600_;
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; 
v___x_601_ = ((lean_object*)(l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___closed__2));
v___x_602_ = lean_unsigned_to_nat(0u);
v___x_603_ = lean_string_memcmp(v_str_596_, v___x_601_, v___x_602_, v___x_602_, v___x_599_);
lean_dec_ref(v_str_596_);
return v___x_603_;
}
}
}
else
{
lean_dec(v___x_595_);
return v___x_593_;
}
}
else
{
return v___x_594_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax___boxed(lean_object* v_n_610_){
_start:
{
uint8_t v_res_611_; lean_object* v_r_612_; 
v_res_611_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax(v_n_610_);
lean_dec(v_n_610_);
v_r_612_ = lean_box(v_res_611_);
return v_r_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken(lean_object* v_n_614_, uint8_t v_escape_615_, lean_object* v_isToken_616_){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = ((lean_object*)(l_Lean_Name_toStringWithToken___closed__0));
if (v_escape_615_ == 0)
{
lean_object* v___x_618_; 
v___x_618_ = l_Lean_Name_toStringWithSep(v___x_617_, v_escape_615_, v_n_614_, v_isToken_616_);
return v___x_618_;
}
else
{
uint8_t v___x_619_; 
lean_inc(v_n_614_);
v___x_619_ = l_Lean_Name_isInaccessibleUserName(v_n_614_);
if (v___x_619_ == 0)
{
uint8_t v___x_620_; 
v___x_620_ = l_Lean_Name_hasMacroScopes(v_n_614_);
if (v___x_620_ == 0)
{
uint8_t v___x_621_; 
v___x_621_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax(v_n_614_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_Name_toStringWithSep(v___x_617_, v_escape_615_, v_n_614_, v_isToken_616_);
return v___x_622_;
}
else
{
lean_object* v___x_623_; 
v___x_623_ = l_Lean_Name_toStringWithSep(v___x_617_, v___x_620_, v_n_614_, v_isToken_616_);
return v___x_623_;
}
}
else
{
lean_object* v___x_624_; 
v___x_624_ = l_Lean_Name_toStringWithSep(v___x_617_, v___x_619_, v_n_614_, v_isToken_616_);
return v___x_624_;
}
}
else
{
uint8_t v___x_625_; lean_object* v___x_626_; 
v___x_625_ = 0;
v___x_626_ = l_Lean_Name_toStringWithSep(v___x_617_, v___x_625_, v_n_614_, v_isToken_616_);
return v___x_626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken___boxed(lean_object* v_n_627_, lean_object* v_escape_628_, lean_object* v_isToken_629_){
_start:
{
uint8_t v_escape_boxed_630_; lean_object* v_res_631_; 
v_escape_boxed_630_ = lean_unbox(v_escape_628_);
v_res_631_ = l_Lean_Name_toStringWithToken(v_n_627_, v_escape_boxed_630_, v_isToken_629_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(lean_object* v_sep_632_, uint8_t v_escape_633_, lean_object* v_n_634_){
_start:
{
switch(lean_obj_tag(v_n_634_))
{
case 0:
{
lean_object* v___x_635_; 
v___x_635_ = ((lean_object*)(l_Lean_Name_toStringWithSep___closed__0));
return v___x_635_;
}
case 1:
{
lean_object* v_pre_636_; lean_object* v_str_637_; 
v_pre_636_ = lean_ctor_get(v_n_634_, 0);
lean_inc(v_pre_636_);
v_str_637_ = lean_ctor_get(v_n_634_, 1);
lean_inc_ref(v_str_637_);
lean_dec_ref_known(v_n_634_, 2);
if (lean_obj_tag(v_pre_636_) == 0)
{
uint8_t v___x_644_; lean_object* v___x_645_; 
v___x_644_ = 0;
v___x_645_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(v_escape_633_, v_str_637_, v___x_644_);
return v___x_645_;
}
else
{
goto v___jp_638_;
}
v___jp_638_:
{
lean_object* v_r_639_; lean_object* v___x_640_; uint8_t v___x_641_; lean_object* v___x_642_; lean_object* v_r_x27_643_; 
v_r_639_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v_sep_632_, v_escape_633_, v_pre_636_);
v___x_640_ = lean_string_append(v_r_639_, v_sep_632_);
v___x_641_ = 0;
v___x_642_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape(v_escape_633_, v_str_637_, v___x_641_);
v_r_x27_643_ = lean_string_append(v___x_640_, v___x_642_);
lean_dec_ref(v___x_642_);
return v_r_x27_643_;
}
}
default: 
{
lean_object* v_pre_646_; lean_object* v_i_647_; 
v_pre_646_ = lean_ctor_get(v_n_634_, 0);
lean_inc(v_pre_646_);
v_i_647_ = lean_ctor_get(v_n_634_, 1);
lean_inc(v_i_647_);
lean_dec_ref_known(v_n_634_, 2);
if (lean_obj_tag(v_pre_646_) == 0)
{
lean_object* v___x_653_; 
v___x_653_ = l_Nat_reprFast(v_i_647_);
lean_dec(v_i_647_);
return v___x_653_;
}
else
{
goto v___jp_648_;
}
v___jp_648_:
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_649_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v_sep_632_, v_escape_633_, v_pre_646_);
v___x_650_ = lean_string_append(v___x_649_, v_sep_632_);
v___x_651_ = l_Nat_reprFast(v_i_647_);
lean_dec(v_i_647_);
v___x_652_ = lean_string_append(v___x_650_, v___x_651_);
lean_dec_ref(v___x_651_);
return v___x_652_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0___boxed(lean_object* v_sep_654_, lean_object* v_escape_655_, lean_object* v_n_656_){
_start:
{
uint8_t v_escape_boxed_657_; lean_object* v_res_658_; 
v_escape_boxed_657_ = lean_unbox(v_escape_655_);
v_res_658_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v_sep_654_, v_escape_boxed_657_, v_n_656_);
lean_dec_ref(v_sep_654_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object* v_n_659_, uint8_t v_escape_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = ((lean_object*)(l_Lean_Name_toStringWithToken___closed__0));
if (v_escape_660_ == 0)
{
lean_object* v___x_662_; 
v___x_662_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v___x_661_, v_escape_660_, v_n_659_);
return v___x_662_;
}
else
{
uint8_t v___x_663_; 
lean_inc(v_n_659_);
v___x_663_ = l_Lean_Name_isInaccessibleUserName(v_n_659_);
if (v___x_663_ == 0)
{
uint8_t v___x_664_; 
v___x_664_ = l_Lean_Name_hasMacroScopes(v_n_659_);
if (v___x_664_ == 0)
{
uint8_t v___x_665_; 
v___x_665_ = l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax(v_n_659_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; 
v___x_666_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v___x_661_, v_escape_660_, v_n_659_);
return v___x_666_;
}
else
{
lean_object* v___x_667_; 
v___x_667_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v___x_661_, v___x_664_, v_n_659_);
return v___x_667_;
}
}
else
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v___x_661_, v___x_663_, v_n_659_);
return v___x_668_;
}
}
else
{
uint8_t v___x_669_; lean_object* v___x_670_; 
v___x_669_ = 0;
v___x_670_ = l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0(v___x_661_, v___x_669_, v_n_659_);
return v___x_670_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0___boxed(lean_object* v_n_671_, lean_object* v_escape_672_){
_start:
{
uint8_t v_escape_boxed_673_; lean_object* v_res_674_; 
v_escape_boxed_673_ = lean_unbox(v_escape_672_);
v_res_674_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_671_, v_escape_boxed_673_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toString(lean_object* v_n_675_, uint8_t v_escape_676_){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_675_, v_escape_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_toString___boxed(lean_object* v_n_678_, lean_object* v_escape_679_){
_start:
{
uint8_t v_escape_boxed_680_; lean_object* v_res_681_; 
v_escape_boxed_680_ = lean_unbox(v_escape_679_);
v_res_681_ = l_Lean_Name_toString(v_n_678_, v_escape_boxed_680_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_instToString___lam__0(lean_object* v_n_682_){
_start:
{
uint8_t v___x_683_; lean_object* v___x_684_; 
v___x_683_ = 1;
v___x_684_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_682_, v___x_683_);
return v___x_684_;
}
}
lean_object* runtime_initialize_Init_Data_String_Substring(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_ToString_Name(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Substring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_ToString_Name(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Substring(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_ToString_Name(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Substring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_ToString_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_ToString_Name(builtin);
}
#ifdef __cplusplus
}
#endif
