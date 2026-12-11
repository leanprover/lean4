// Lean compiler output
// Module: Lean.Compiler.NameMangling
// Imports: public import Lean.Setup import Init.Data.String.TakeDrop import Init.Data.UInt.Lemmas import Init.Omega import Init.Data.String.Lemmas.FindPos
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
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
uint32_t lean_uint32_shift_left(uint32_t, uint32_t);
uint32_t lean_uint32_shift_right(uint32_t, uint32_t);
uint32_t lean_uint32_land(uint32_t, uint32_t);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
uint32_t l_Char_ofNat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg___boxed(lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Compiler_NameMangling_0__String_digitChar(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_digitChar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_U"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_u"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__2 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "__"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__3 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Internal_mangle___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_Internal_mangle___closed__0 = (const lean_object*)&l_String_Internal_mangle___closed__0_value;
LEAN_EXPORT lean_object* l_String_Internal_mangle(lean_object*);
LEAN_EXPORT lean_object* l_String_Internal_mangle___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_fromHex_x3f(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_fromHex_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "00"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_00"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__2 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_mangle(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_mangle___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkMangledBoxedName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "___boxed"};
static const lean_object* l_Lean_mkMangledBoxedName___closed__0 = (const lean_object*)&l_Lean_mkMangledBoxedName___closed__0_value;
static const lean_string_object l_Lean_mkMangledBoxedName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "_00__boxed"};
static const lean_object* l_Lean_mkMangledBoxedName___closed__1 = (const lean_object*)&l_Lean_mkMangledBoxedName___closed__1_value;
LEAN_EXPORT lean_object* lean_mk_mangled_boxed_name(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationStem(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationStem___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkModuleInitializationPrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "runtime_"};
static const lean_object* l_Lean_mkModuleInitializationPrefix___closed__0 = (const lean_object*)&l_Lean_mkModuleInitializationPrefix___closed__0_value;
static const lean_string_object l_Lean_mkModuleInitializationPrefix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "meta_"};
static const lean_object* l_Lean_mkModuleInitializationPrefix___closed__1 = (const lean_object*)&l_Lean_mkModuleInitializationPrefix___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationPrefix(uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationPrefix___boxed(lean_object*);
static const lean_string_object l_Lean_mkModuleInitializationFunctionName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "initialize_"};
static const lean_object* l_Lean_mkModuleInitializationFunctionName___closed__0 = (const lean_object*)&l_Lean_mkModuleInitializationFunctionName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationFunctionName(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationFunctionName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkPackageSymbolPrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "l_"};
static const lean_object* l_Lean_mkPackageSymbolPrefix___closed__0 = (const lean_object*)&l_Lean_mkPackageSymbolPrefix___closed__0_value;
static const lean_string_object l_Lean_mkPackageSymbolPrefix___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lp_"};
static const lean_object* l_Lean_mkPackageSymbolPrefix___closed__1 = (const lean_object*)&l_Lean_mkPackageSymbolPrefix___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkPackageSymbolPrefix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPackageSymbolPrefix___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_demangle(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_demangle___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_demangle_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_demangle_x3f___boxed(lean_object*);
LEAN_EXPORT uint32_t l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg(uint32_t v_n_1_){
_start:
{
uint32_t v___x_2_; uint8_t v___x_3_; 
v___x_2_ = 10;
v___x_3_ = lean_uint32_dec_lt(v_n_1_, v___x_2_);
if (v___x_3_ == 0)
{
uint32_t v___x_4_; uint32_t v___x_5_; 
v___x_4_ = 87;
v___x_5_ = lean_uint32_add(v_n_1_, v___x_4_);
return v___x_5_;
}
else
{
uint32_t v___x_6_; uint32_t v___x_7_; 
v___x_6_ = 48;
v___x_7_ = lean_uint32_add(v_n_1_, v___x_6_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg___boxed(lean_object* v_n_8_){
_start:
{
uint32_t v_n_boxed_9_; uint32_t v_res_10_; lean_object* v_r_11_; 
v_n_boxed_9_ = lean_unbox_uint32(v_n_8_);
lean_dec(v_n_8_);
v_res_10_ = l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg(v_n_boxed_9_);
v_r_11_ = lean_box_uint32(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint32_t l___private_Lean_Compiler_NameMangling_0__String_digitChar(uint32_t v_n_12_, lean_object* v_h_13_){
_start:
{
uint32_t v___x_14_; 
v___x_14_ = l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg(v_n_12_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_digitChar___boxed(lean_object* v_n_15_, lean_object* v_h_16_){
_start:
{
uint32_t v_n_boxed_17_; uint32_t v_res_18_; lean_object* v_r_19_; 
v_n_boxed_17_ = lean_unbox_uint32(v_n_15_);
lean_dec(v_n_15_);
v_res_18_ = l___private_Lean_Compiler_NameMangling_0__String_digitChar(v_n_boxed_17_, v_h_16_);
v_r_19_ = lean_box_uint32(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex(lean_object* v_n_20_, uint32_t v_val_21_, lean_object* v_s_22_){
_start:
{
lean_object* v_zero_23_; uint8_t v_isZero_24_; 
v_zero_23_ = lean_unsigned_to_nat(0u);
v_isZero_24_ = lean_nat_dec_eq(v_n_20_, v_zero_23_);
if (v_isZero_24_ == 1)
{
lean_dec(v_n_20_);
return v_s_22_;
}
else
{
lean_object* v_one_25_; lean_object* v_n_26_; uint32_t v___x_27_; uint32_t v___x_28_; uint32_t v___x_29_; uint32_t v___x_30_; uint32_t v___x_31_; uint32_t v_i_32_; uint32_t v___x_33_; lean_object* v___x_34_; 
v_one_25_ = lean_unsigned_to_nat(1u);
v_n_26_ = lean_nat_sub(v_n_20_, v_one_25_);
lean_dec(v_n_20_);
v___x_27_ = lean_uint32_of_nat(v_n_26_);
v___x_28_ = 2;
v___x_29_ = lean_uint32_shift_left(v___x_27_, v___x_28_);
v___x_30_ = lean_uint32_shift_right(v_val_21_, v___x_29_);
v___x_31_ = 15;
v_i_32_ = lean_uint32_land(v___x_30_, v___x_31_);
v___x_33_ = l___private_Lean_Compiler_NameMangling_0__String_digitChar___redArg(v_i_32_);
v___x_34_ = lean_string_push(v_s_22_, v___x_33_);
v_n_20_ = v_n_26_;
v_s_22_ = v___x_34_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex___boxed(lean_object* v_n_36_, lean_object* v_val_37_, lean_object* v_s_38_){
_start:
{
uint32_t v_val_boxed_39_; lean_object* v_res_40_; 
v_val_boxed_39_ = lean_unbox_uint32(v_val_37_);
lean_dec(v_val_37_);
v_res_40_ = l___private_Lean_Compiler_NameMangling_0__String_pushHex(v_n_36_, v_val_boxed_39_, v_s_38_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux(lean_object* v_s_45_, lean_object* v_pos_46_, lean_object* v_r_47_){
_start:
{
lean_object* v___x_48_; uint8_t v_decide_49_; 
v___x_48_ = lean_string_utf8_byte_size(v_s_45_);
v_decide_49_ = lean_nat_dec_eq(v_pos_46_, v___x_48_);
if (v_decide_49_ == 0)
{
uint32_t v_c_50_; lean_object* v_pos_51_; uint32_t v___x_91_; uint8_t v___x_92_; 
v_c_50_ = lean_string_utf8_get_fast(v_s_45_, v_pos_46_);
v_pos_51_ = lean_string_utf8_next_fast(v_s_45_, v_pos_46_);
lean_dec(v_pos_46_);
v___x_91_ = 65;
v___x_92_ = lean_uint32_dec_le(v___x_91_, v_c_50_);
if (v___x_92_ == 0)
{
goto v___jp_86_;
}
else
{
uint32_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 90;
v___x_94_ = lean_uint32_dec_le(v_c_50_, v___x_93_);
if (v___x_94_ == 0)
{
goto v___jp_86_;
}
else
{
goto v___jp_78_;
}
}
v___jp_52_:
{
uint32_t v___x_53_; uint8_t v___x_54_; 
v___x_53_ = 95;
v___x_54_ = lean_uint32_dec_eq(v_c_50_, v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_55_ = lean_uint32_to_nat(v_c_50_);
v___x_56_ = lean_unsigned_to_nat(256u);
v___x_57_ = lean_nat_dec_lt(v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; uint8_t v___x_59_; 
v___x_58_ = lean_unsigned_to_nat(65536u);
v___x_59_ = lean_nat_dec_lt(v___x_55_, v___x_58_);
lean_dec(v___x_55_);
if (v___x_59_ == 0)
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_60_ = lean_unsigned_to_nat(8u);
v___x_61_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__0));
v___x_62_ = lean_string_append(v_r_47_, v___x_61_);
v___x_63_ = l___private_Lean_Compiler_NameMangling_0__String_pushHex(v___x_60_, v_c_50_, v___x_62_);
v_pos_46_ = v_pos_51_;
v_r_47_ = v___x_63_;
goto _start;
}
else
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_65_ = lean_unsigned_to_nat(4u);
v___x_66_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__1));
v___x_67_ = lean_string_append(v_r_47_, v___x_66_);
v___x_68_ = l___private_Lean_Compiler_NameMangling_0__String_pushHex(v___x_65_, v_c_50_, v___x_67_);
v_pos_46_ = v_pos_51_;
v_r_47_ = v___x_68_;
goto _start;
}
}
else
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
lean_dec(v___x_55_);
v___x_70_ = lean_unsigned_to_nat(2u);
v___x_71_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__2));
v___x_72_ = lean_string_append(v_r_47_, v___x_71_);
v___x_73_ = l___private_Lean_Compiler_NameMangling_0__String_pushHex(v___x_70_, v_c_50_, v___x_72_);
v_pos_46_ = v_pos_51_;
v_r_47_ = v___x_73_;
goto _start;
}
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__3));
v___x_76_ = lean_string_append(v_r_47_, v___x_75_);
v_pos_46_ = v_pos_51_;
v_r_47_ = v___x_76_;
goto _start;
}
}
v___jp_78_:
{
lean_object* v___x_79_; 
v___x_79_ = lean_string_push(v_r_47_, v_c_50_);
v_pos_46_ = v_pos_51_;
v_r_47_ = v___x_79_;
goto _start;
}
v___jp_81_:
{
uint32_t v___x_82_; uint8_t v___x_83_; 
v___x_82_ = 48;
v___x_83_ = lean_uint32_dec_le(v___x_82_, v_c_50_);
if (v___x_83_ == 0)
{
goto v___jp_52_;
}
else
{
uint32_t v___x_84_; uint8_t v___x_85_; 
v___x_84_ = 57;
v___x_85_ = lean_uint32_dec_le(v_c_50_, v___x_84_);
if (v___x_85_ == 0)
{
goto v___jp_52_;
}
else
{
goto v___jp_78_;
}
}
}
v___jp_86_:
{
uint32_t v___x_87_; uint8_t v___x_88_; 
v___x_87_ = 97;
v___x_88_ = lean_uint32_dec_le(v___x_87_, v_c_50_);
if (v___x_88_ == 0)
{
goto v___jp_81_;
}
else
{
uint32_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 122;
v___x_90_ = lean_uint32_dec_le(v_c_50_, v___x_89_);
if (v___x_90_ == 0)
{
goto v___jp_81_;
}
else
{
goto v___jp_78_;
}
}
}
}
else
{
lean_dec(v_pos_46_);
return v_r_47_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_mangleAux___boxed(lean_object* v_s_95_, lean_object* v_pos_96_, lean_object* v_r_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l___private_Lean_Compiler_NameMangling_0__String_mangleAux(v_s_95_, v_pos_96_, v_r_97_);
lean_dec_ref(v_s_95_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_String_Internal_mangle(lean_object* v_s_100_){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_101_ = lean_unsigned_to_nat(0u);
v___x_102_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_103_ = l___private_Lean_Compiler_NameMangling_0__String_mangleAux(v_s_100_, v___x_101_, v___x_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_String_Internal_mangle___boxed(lean_object* v_s_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_String_Internal_mangle(v_s_104_);
lean_dec_ref(v_s_104_);
return v_res_105_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(lean_object* v_x_106_, lean_object* v_x_107_, lean_object* v_x_108_){
_start:
{
lean_object* v_zero_109_; uint8_t v_isZero_110_; 
v_zero_109_ = lean_unsigned_to_nat(0u);
v_isZero_110_ = lean_nat_dec_eq(v_x_106_, v_zero_109_);
if (v_isZero_110_ == 1)
{
lean_dec(v_x_108_);
lean_dec(v_x_106_);
return v_isZero_110_;
}
else
{
lean_object* v___x_111_; uint8_t v_decide_112_; 
v___x_111_ = lean_string_utf8_byte_size(v_x_107_);
v_decide_112_ = lean_nat_dec_eq(v_x_108_, v___x_111_);
if (v_decide_112_ == 0)
{
lean_object* v_one_113_; lean_object* v_n_114_; uint32_t v_ch_118_; uint32_t v___x_124_; uint8_t v___x_125_; 
v_one_113_ = lean_unsigned_to_nat(1u);
v_n_114_ = lean_nat_sub(v_x_106_, v_one_113_);
lean_dec(v_x_106_);
v_ch_118_ = lean_string_utf8_get_fast(v_x_107_, v_x_108_);
v___x_124_ = 48;
v___x_125_ = lean_uint32_dec_le(v___x_124_, v_ch_118_);
if (v___x_125_ == 0)
{
goto v___jp_119_;
}
else
{
uint32_t v___x_126_; uint8_t v___x_127_; 
v___x_126_ = 57;
v___x_127_ = lean_uint32_dec_le(v_ch_118_, v___x_126_);
if (v___x_127_ == 0)
{
goto v___jp_119_;
}
else
{
goto v___jp_115_;
}
}
v___jp_115_:
{
lean_object* v___x_116_; 
v___x_116_ = lean_string_utf8_next_fast(v_x_107_, v_x_108_);
lean_dec(v_x_108_);
v_x_106_ = v_n_114_;
v_x_108_ = v___x_116_;
goto _start;
}
v___jp_119_:
{
uint32_t v___x_120_; uint8_t v___x_121_; 
v___x_120_ = 97;
v___x_121_ = lean_uint32_dec_le(v___x_120_, v_ch_118_);
if (v___x_121_ == 0)
{
lean_dec(v_n_114_);
lean_dec(v_x_108_);
return v_decide_112_;
}
else
{
uint32_t v___x_122_; uint8_t v___x_123_; 
v___x_122_ = 102;
v___x_123_ = lean_uint32_dec_le(v_ch_118_, v___x_122_);
if (v___x_123_ == 0)
{
lean_dec(v_n_114_);
lean_dec(v_x_108_);
return v_decide_112_;
}
else
{
goto v___jp_115_;
}
}
}
}
else
{
lean_dec(v_x_108_);
lean_dec(v_x_106_);
return v_isZero_110_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex___boxed(lean_object* v_x_128_, lean_object* v_x_129_, lean_object* v_x_130_){
_start:
{
uint8_t v_res_131_; lean_object* v_r_132_; 
v_res_131_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v_x_128_, v_x_129_, v_x_130_);
lean_dec_ref(v_x_129_);
v_r_132_ = lean_box(v_res_131_);
return v_r_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_fromHex_x3f(uint32_t v_c_133_){
_start:
{
uint32_t v___x_145_; uint8_t v___x_146_; 
v___x_145_ = 48;
v___x_146_ = lean_uint32_dec_le(v___x_145_, v_c_133_);
if (v___x_146_ == 0)
{
goto v___jp_134_;
}
else
{
uint32_t v___x_147_; uint8_t v___x_148_; 
v___x_147_ = 57;
v___x_148_ = lean_uint32_dec_le(v_c_133_, v___x_147_);
if (v___x_148_ == 0)
{
goto v___jp_134_;
}
else
{
uint32_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_uint32_sub(v_c_133_, v___x_145_);
v___x_150_ = lean_uint32_to_nat(v___x_149_);
v___x_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
return v___x_151_;
}
}
v___jp_134_:
{
uint32_t v___x_135_; uint8_t v___x_136_; 
v___x_135_ = 97;
v___x_136_ = lean_uint32_dec_le(v___x_135_, v_c_133_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; 
v___x_137_ = lean_box(0);
return v___x_137_;
}
else
{
uint32_t v___x_138_; uint8_t v___x_139_; 
v___x_138_ = 102;
v___x_139_ = lean_uint32_dec_le(v_c_133_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; 
v___x_140_ = lean_box(0);
return v___x_140_;
}
else
{
uint32_t v___x_141_; uint32_t v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_141_ = 87;
v___x_142_ = lean_uint32_sub(v_c_133_, v___x_141_);
v___x_143_ = lean_uint32_to_nat(v___x_142_);
v___x_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
return v___x_144_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_fromHex_x3f___boxed(lean_object* v_c_152_){
_start:
{
uint32_t v_c_boxed_153_; lean_object* v_res_154_; 
v_c_boxed_153_ = lean_unbox_uint32(v_c_152_);
lean_dec(v_c_152_);
v_res_154_ = l___private_Lean_Compiler_NameMangling_0__Lean_fromHex_x3f(v_c_boxed_153_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(lean_object* v_k_155_, lean_object* v_s_156_, lean_object* v_p_157_, lean_object* v_acc_158_){
_start:
{
lean_object* v_zero_159_; uint8_t v_isZero_160_; 
v_zero_159_ = lean_unsigned_to_nat(0u);
v_isZero_160_ = lean_nat_dec_eq(v_k_155_, v_zero_159_);
if (v_isZero_160_ == 1)
{
lean_object* v___x_161_; lean_object* v___x_162_; 
lean_dec(v_k_155_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_p_157_);
lean_ctor_set(v___x_161_, 1, v_acc_158_);
v___x_162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_162_, 0, v___x_161_);
return v___x_162_;
}
else
{
lean_object* v___x_163_; uint8_t v_decide_164_; 
v___x_163_ = lean_string_utf8_byte_size(v_s_156_);
v_decide_164_ = lean_nat_dec_eq(v_p_157_, v___x_163_);
if (v_decide_164_ == 0)
{
uint32_t v___x_165_; lean_object* v___x_166_; 
v___x_165_ = lean_string_utf8_get_fast(v_s_156_, v_p_157_);
v___x_166_ = l___private_Lean_Compiler_NameMangling_0__Lean_fromHex_x3f(v___x_165_);
if (lean_obj_tag(v___x_166_) == 0)
{
lean_object* v___x_167_; 
lean_dec(v_acc_158_);
lean_dec(v_p_157_);
lean_dec(v_k_155_);
v___x_167_ = lean_box(0);
return v___x_167_;
}
else
{
lean_object* v_val_168_; lean_object* v_one_169_; lean_object* v_n_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v_val_168_ = lean_ctor_get(v___x_166_, 0);
lean_inc(v_val_168_);
lean_dec_ref_known(v___x_166_, 1);
v_one_169_ = lean_unsigned_to_nat(1u);
v_n_170_ = lean_nat_sub(v_k_155_, v_one_169_);
lean_dec(v_k_155_);
v___x_171_ = lean_string_utf8_next_fast(v_s_156_, v_p_157_);
lean_dec(v_p_157_);
v___x_172_ = lean_unsigned_to_nat(4u);
v___x_173_ = lean_nat_shiftl(v_acc_158_, v___x_172_);
lean_dec(v_acc_158_);
v___x_174_ = lean_nat_lor(v___x_173_, v_val_168_);
lean_dec(v_val_168_);
lean_dec(v___x_173_);
v_k_155_ = v_n_170_;
v_p_157_ = v___x_171_;
v_acc_158_ = v___x_174_;
goto _start;
}
}
else
{
lean_object* v___x_176_; 
lean_dec(v_acc_158_);
lean_dec(v_p_157_);
lean_dec(v_k_155_);
v___x_176_ = lean_box(0);
return v___x_176_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f___boxed(lean_object* v_k_177_, lean_object* v_s_178_, lean_object* v_p_179_, lean_object* v_acc_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v_k_177_, v_s_178_, v_p_179_, v_acc_180_);
lean_dec_ref(v_s_178_);
return v_res_181_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(lean_object* v_s_182_, lean_object* v_p_183_){
_start:
{
lean_object* v___x_184_; uint8_t v_decide_185_; 
v___x_184_ = lean_string_utf8_byte_size(v_s_182_);
v_decide_185_ = lean_nat_dec_eq(v_p_183_, v___x_184_);
if (v_decide_185_ == 0)
{
uint32_t v_b_186_; uint32_t v___x_187_; uint8_t v___x_188_; 
v_b_186_ = lean_string_utf8_get_fast(v_s_182_, v_p_183_);
v___x_187_ = 95;
v___x_188_ = lean_uint32_dec_eq(v_b_186_, v___x_187_);
if (v___x_188_ == 0)
{
uint32_t v___x_189_; uint8_t v___x_190_; 
v___x_189_ = 120;
v___x_190_ = lean_uint32_dec_eq(v_b_186_, v___x_189_);
if (v___x_190_ == 0)
{
uint32_t v___x_191_; uint8_t v___x_192_; 
v___x_191_ = 117;
v___x_192_ = lean_uint32_dec_eq(v_b_186_, v___x_191_);
if (v___x_192_ == 0)
{
uint32_t v___x_193_; uint8_t v___x_194_; 
v___x_193_ = 85;
v___x_194_ = lean_uint32_dec_eq(v_b_186_, v___x_193_);
if (v___x_194_ == 0)
{
uint32_t v___x_195_; uint8_t v___x_196_; 
lean_dec(v_p_183_);
v___x_195_ = 48;
v___x_196_ = lean_uint32_dec_le(v___x_195_, v_b_186_);
if (v___x_196_ == 0)
{
return v___x_194_;
}
else
{
uint32_t v___x_197_; uint8_t v___x_198_; 
v___x_197_ = 57;
v___x_198_ = lean_uint32_dec_le(v_b_186_, v___x_197_);
return v___x_198_;
}
}
else
{
lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_199_ = lean_unsigned_to_nat(8u);
v___x_200_ = lean_string_utf8_next_fast(v_s_182_, v_p_183_);
lean_dec(v_p_183_);
v___x_201_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v___x_199_, v_s_182_, v___x_200_);
return v___x_201_;
}
}
else
{
lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_202_ = lean_unsigned_to_nat(4u);
v___x_203_ = lean_string_utf8_next_fast(v_s_182_, v_p_183_);
lean_dec(v_p_183_);
v___x_204_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v___x_202_, v_s_182_, v___x_203_);
return v___x_204_;
}
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v___x_205_ = lean_unsigned_to_nat(2u);
v___x_206_ = lean_string_utf8_next_fast(v_s_182_, v_p_183_);
lean_dec(v_p_183_);
v___x_207_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v___x_205_, v_s_182_, v___x_206_);
return v___x_207_;
}
}
else
{
lean_object* v___x_208_; 
v___x_208_ = lean_string_utf8_next_fast(v_s_182_, v_p_183_);
lean_dec(v_p_183_);
v_p_183_ = v___x_208_;
goto _start;
}
}
else
{
lean_dec(v_p_183_);
return v_decide_185_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation___boxed(lean_object* v_s_210_, lean_object* v_p_211_){
_start:
{
uint8_t v_res_212_; lean_object* v_r_213_; 
v_res_212_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(v_s_210_, v_p_211_);
lean_dec_ref(v_s_210_);
v_r_213_ = lean_box(v_res_212_);
return v_r_213_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(lean_object* v_prev_214_, lean_object* v_next_215_){
_start:
{
if (lean_obj_tag(v_prev_214_) == 1)
{
lean_object* v_str_219_; lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v_decide_222_; 
v_str_219_ = lean_ctor_get(v_prev_214_, 1);
v___x_220_ = lean_string_utf8_byte_size(v_str_219_);
v___x_221_ = lean_unsigned_to_nat(0u);
v_decide_222_ = lean_nat_dec_eq(v___x_220_, v___x_221_);
if (v_decide_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; uint32_t v___x_227_; uint32_t v___x_228_; uint8_t v___x_229_; 
lean_inc_ref(v_str_219_);
v___x_223_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_223_, 0, v_str_219_);
lean_ctor_set(v___x_223_, 1, v___x_221_);
lean_ctor_set(v___x_223_, 2, v___x_220_);
v___x_224_ = lean_unsigned_to_nat(1u);
v___x_225_ = lean_nat_sub(v___x_220_, v___x_224_);
v___x_226_ = l_String_Slice_posLE(v___x_223_, v___x_225_);
lean_dec_ref_known(v___x_223_, 3);
v___x_227_ = lean_string_utf8_get_fast(v_str_219_, v___x_226_);
lean_dec(v___x_226_);
v___x_228_ = 95;
v___x_229_ = lean_uint32_dec_eq(v___x_227_, v___x_228_);
if (v___x_229_ == 0)
{
goto v___jp_216_;
}
else
{
return v___x_229_;
}
}
else
{
goto v___jp_216_;
}
}
else
{
goto v___jp_216_;
}
v___jp_216_:
{
lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(v_next_215_, v___x_217_);
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation___boxed(lean_object* v_prev_230_, lean_object* v_next_231_){
_start:
{
uint8_t v_res_232_; lean_object* v_r_233_; 
v_res_232_ = l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(v_prev_230_, v_next_231_);
lean_dec_ref(v_next_231_);
lean_dec(v_prev_230_);
v_r_233_ = lean_box(v_res_232_);
return v_r_233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(lean_object* v_x_237_){
_start:
{
switch(lean_obj_tag(v_x_237_))
{
case 0:
{
lean_object* v___x_238_; 
v___x_238_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
return v___x_238_;
}
case 1:
{
lean_object* v_pre_239_; lean_object* v_str_240_; lean_object* v_m_241_; 
v_pre_239_ = lean_ctor_get(v_x_237_, 0);
v_str_240_ = lean_ctor_get(v_x_237_, 1);
v_m_241_ = l_String_Internal_mangle(v_str_240_);
if (lean_obj_tag(v_pre_239_) == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = lean_unsigned_to_nat(0u);
v___x_243_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(v_m_241_, v___x_242_);
if (v___x_243_ == 0)
{
return v_m_241_;
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0));
v___x_245_ = lean_string_append(v___x_244_, v_m_241_);
lean_dec_ref(v_m_241_);
return v___x_245_;
}
}
else
{
lean_object* v_m1_246_; lean_object* v___y_248_; uint8_t v___x_251_; 
v_m1_246_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_pre_239_);
v___x_251_ = l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(v_pre_239_, v_m_241_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; 
v___x_252_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1));
v___y_248_ = v___x_252_;
goto v___jp_247_;
}
else
{
lean_object* v___x_253_; 
v___x_253_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__2));
v___y_248_ = v___x_253_;
goto v___jp_247_;
}
v___jp_247_:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_string_append(v_m1_246_, v___y_248_);
v___x_250_ = lean_string_append(v___x_249_, v_m_241_);
lean_dec_ref(v_m_241_);
return v___x_250_;
}
}
}
default: 
{
lean_object* v_pre_254_; 
v_pre_254_ = lean_ctor_get(v_x_237_, 0);
if (lean_obj_tag(v_pre_254_) == 0)
{
lean_object* v_i_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v_i_255_ = lean_ctor_get(v_x_237_, 1);
v___x_256_ = l_Nat_reprFast(v_i_255_);
v___x_257_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1));
v___x_258_ = lean_string_append(v___x_256_, v___x_257_);
return v___x_258_;
}
else
{
lean_object* v_i_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v_i_259_ = lean_ctor_get(v_x_237_, 1);
v___x_260_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_pre_254_);
v___x_261_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1));
v___x_262_ = lean_string_append(v___x_260_, v___x_261_);
v___x_263_ = l_Nat_reprFast(v_i_259_);
v___x_264_ = lean_string_append(v___x_262_, v___x_263_);
lean_dec_ref(v___x_263_);
v___x_265_ = lean_string_append(v___x_264_, v___x_261_);
return v___x_265_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___boxed(lean_object* v_x_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_x_266_);
lean_dec(v_x_266_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_mangle(lean_object* v_n_268_, lean_object* v_pre_269_){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_n_268_);
v___x_271_ = lean_string_append(v_pre_269_, v___x_270_);
lean_dec_ref(v___x_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_mangle___boxed(lean_object* v_n_272_, lean_object* v_pre_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_Name_mangle(v_n_272_, v_pre_273_);
lean_dec(v_n_272_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* lean_mk_mangled_boxed_name(lean_object* v_s_277_){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_281_ = lean_string_utf8_byte_size(v_s_277_);
v___x_282_ = lean_unsigned_to_nat(2u);
v___x_283_ = lean_nat_dec_le(v___x_282_, v___x_281_);
if (v___x_283_ == 0)
{
goto v___jp_278_;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_284_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__3));
v___x_285_ = lean_unsigned_to_nat(0u);
v___x_286_ = lean_nat_sub(v___x_281_, v___x_282_);
v___x_287_ = lean_string_memcmp(v_s_277_, v___x_284_, v___x_286_, v___x_285_, v___x_282_);
lean_dec(v___x_286_);
if (v___x_287_ == 0)
{
goto v___jp_278_;
}
else
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = ((lean_object*)(l_Lean_mkMangledBoxedName___closed__1));
v___x_289_ = lean_string_append(v_s_277_, v___x_288_);
return v___x_289_;
}
}
v___jp_278_:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = ((lean_object*)(l_Lean_mkMangledBoxedName___closed__0));
v___x_280_ = lean_string_append(v_s_277_, v___x_279_);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationStem(lean_object* v_moduleName_290_, lean_object* v_pkg_x3f_291_){
_start:
{
if (lean_obj_tag(v_pkg_x3f_291_) == 0)
{
lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_292_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_293_ = l_Lean_Name_mangle(v_moduleName_290_, v___x_292_);
return v___x_293_;
}
else
{
lean_object* v_val_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v_val_294_ = lean_ctor_get(v_pkg_x3f_291_, 0);
v___x_295_ = l_String_Internal_mangle(v_val_294_);
v___x_296_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1));
v___x_297_ = lean_string_append(v___x_295_, v___x_296_);
v___x_298_ = l_Lean_Name_mangle(v_moduleName_290_, v___x_297_);
return v___x_298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationStem___boxed(lean_object* v_moduleName_299_, lean_object* v_pkg_x3f_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_mkModuleInitializationStem(v_moduleName_299_, v_pkg_x3f_300_);
lean_dec(v_pkg_x3f_300_);
lean_dec(v_moduleName_299_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationPrefix(uint8_t v_phases_304_){
_start:
{
switch(v_phases_304_)
{
case 0:
{
lean_object* v___x_305_; 
v___x_305_ = ((lean_object*)(l_Lean_mkModuleInitializationPrefix___closed__0));
return v___x_305_;
}
case 1:
{
lean_object* v___x_306_; 
v___x_306_ = ((lean_object*)(l_Lean_mkModuleInitializationPrefix___closed__1));
return v___x_306_;
}
default: 
{
lean_object* v___x_307_; 
v___x_307_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
return v___x_307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationPrefix___boxed(lean_object* v_phases_308_){
_start:
{
uint8_t v_phases_boxed_309_; lean_object* v_res_310_; 
v_phases_boxed_309_ = lean_unbox(v_phases_308_);
v_res_310_ = l_Lean_mkModuleInitializationPrefix(v_phases_boxed_309_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationFunctionName(lean_object* v_moduleName_312_, lean_object* v_pkg_x3f_313_, uint8_t v_phases_314_){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_315_ = l_Lean_mkModuleInitializationPrefix(v_phases_314_);
v___x_316_ = ((lean_object*)(l_Lean_mkModuleInitializationFunctionName___closed__0));
v___x_317_ = lean_string_append(v___x_315_, v___x_316_);
v___x_318_ = l_Lean_mkModuleInitializationStem(v_moduleName_312_, v_pkg_x3f_313_);
v___x_319_ = lean_string_append(v___x_317_, v___x_318_);
lean_dec_ref(v___x_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationFunctionName___boxed(lean_object* v_moduleName_320_, lean_object* v_pkg_x3f_321_, lean_object* v_phases_322_){
_start:
{
uint8_t v_phases_boxed_323_; lean_object* v_res_324_; 
v_phases_boxed_323_ = lean_unbox(v_phases_322_);
v_res_324_ = l_Lean_mkModuleInitializationFunctionName(v_moduleName_320_, v_pkg_x3f_321_, v_phases_boxed_323_);
lean_dec(v_pkg_x3f_321_);
lean_dec(v_moduleName_320_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPackageSymbolPrefix(lean_object* v_pkg_x3f_327_){
_start:
{
if (lean_obj_tag(v_pkg_x3f_327_) == 0)
{
lean_object* v___x_328_; 
v___x_328_ = ((lean_object*)(l_Lean_mkPackageSymbolPrefix___closed__0));
return v___x_328_;
}
else
{
lean_object* v_val_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v_val_329_ = lean_ctor_get(v_pkg_x3f_327_, 0);
v___x_330_ = ((lean_object*)(l_Lean_mkPackageSymbolPrefix___closed__1));
v___x_331_ = l_String_Internal_mangle(v_val_329_);
v___x_332_ = lean_string_append(v___x_330_, v___x_331_);
lean_dec_ref(v___x_331_);
v___x_333_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1));
v___x_334_ = lean_string_append(v___x_332_, v___x_333_);
return v___x_334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkPackageSymbolPrefix___boxed(lean_object* v_pkg_x3f_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = l_Lean_mkPackageSymbolPrefix(v_pkg_x3f_335_);
lean_dec(v_pkg_x3f_335_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(lean_object* v_x_337_, lean_object* v_x_338_){
_start:
{
lean_object* v_zero_339_; uint8_t v_isZero_340_; 
v_zero_339_ = lean_unsigned_to_nat(0u);
v_isZero_340_ = lean_nat_dec_eq(v_x_337_, v_zero_339_);
if (v_isZero_340_ == 1)
{
lean_dec(v_x_337_);
return v_x_338_;
}
else
{
uint32_t v___x_341_; lean_object* v_one_342_; lean_object* v_n_343_; lean_object* v___x_344_; 
v___x_341_ = 95;
v_one_342_ = lean_unsigned_to_nat(1u);
v_n_343_ = lean_nat_sub(v_x_337_, v_one_342_);
lean_dec(v_x_337_);
v___x_344_ = lean_string_push(v_x_338_, v___x_341_);
v_x_337_ = v_n_343_;
v_x_338_ = v___x_344_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(lean_object* v_s_346_, lean_object* v_p_u2080_347_, lean_object* v_res_348_, lean_object* v_acc_349_, lean_object* v_ucount_350_){
_start:
{
lean_object* v___x_351_; uint8_t v_decide_352_; 
v___x_351_ = lean_string_utf8_byte_size(v_s_346_);
v_decide_352_ = lean_nat_dec_eq(v_p_u2080_347_, v___x_351_);
if (v_decide_352_ == 0)
{
uint32_t v_ch_353_; lean_object* v_p_354_; uint32_t v___x_355_; uint8_t v___x_356_; 
v_ch_353_ = lean_string_utf8_get_fast(v_s_346_, v_p_u2080_347_);
v_p_354_ = lean_string_utf8_next_fast(v_s_346_, v_p_u2080_347_);
lean_dec(v_p_u2080_347_);
v___x_355_ = 95;
v___x_356_ = lean_uint32_dec_eq(v_ch_353_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_409_; 
v___x_357_ = lean_unsigned_to_nat(2u);
v___x_358_ = lean_nat_mod(v_ucount_350_, v___x_357_);
v___x_359_ = lean_unsigned_to_nat(0u);
v___x_409_ = lean_nat_dec_eq(v___x_358_, v___x_359_);
lean_dec(v___x_358_);
if (v___x_409_ == 0)
{
uint32_t v___x_410_; uint8_t v___x_411_; 
v___x_410_ = 48;
v___x_411_ = lean_uint32_dec_le(v___x_410_, v_ch_353_);
if (v___x_411_ == 0)
{
goto v___jp_396_;
}
else
{
uint32_t v___x_412_; uint8_t v___x_413_; 
v___x_412_ = 57;
v___x_413_ = lean_uint32_dec_le(v_ch_353_, v___x_412_);
if (v___x_413_ == 0)
{
goto v___jp_396_;
}
else
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v_res_417_; uint8_t v___x_422_; 
v___x_414_ = lean_unsigned_to_nat(1u);
v___x_415_ = lean_nat_shiftr(v_ucount_350_, v___x_414_);
lean_dec(v_ucount_350_);
v___x_416_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_415_, v_acc_349_);
v_res_417_ = l_Lean_Name_str___override(v_res_348_, v___x_416_);
v___x_422_ = lean_uint32_dec_eq(v_ch_353_, v___x_410_);
if (v___x_422_ == 0)
{
goto v___jp_418_;
}
else
{
uint8_t v_decide_423_; 
v_decide_423_ = lean_nat_dec_eq(v_p_354_, v___x_351_);
if (v_decide_423_ == 0)
{
uint32_t v___x_424_; uint8_t v___x_425_; 
v___x_424_ = lean_string_utf8_get_fast(v_s_346_, v_p_354_);
v___x_425_ = lean_uint32_dec_eq(v___x_424_, v___x_410_);
if (v___x_425_ == 0)
{
goto v___jp_418_;
}
else
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = lean_string_utf8_next_fast(v_s_346_, v_p_354_);
v___x_427_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v_p_u2080_347_ = v___x_426_;
v_res_348_ = v_res_417_;
v_acc_349_ = v___x_427_;
v_ucount_350_ = v___x_359_;
goto _start;
}
}
else
{
goto v___jp_418_;
}
}
v___jp_418_:
{
uint32_t v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_419_ = lean_uint32_sub(v_ch_353_, v___x_410_);
v___x_420_ = lean_uint32_to_nat(v___x_419_);
v___x_421_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(v_s_346_, v_p_354_, v_res_417_, v___x_420_);
return v___x_421_;
}
}
}
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_429_ = lean_unsigned_to_nat(1u);
v___x_430_ = lean_nat_shiftr(v_ucount_350_, v___x_429_);
lean_dec(v_ucount_350_);
v___x_431_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_430_, v_acc_349_);
v___x_432_ = lean_string_push(v___x_431_, v_ch_353_);
v_p_u2080_347_ = v_p_354_;
v_acc_349_ = v___x_432_;
v_ucount_350_ = v___x_359_;
goto _start;
}
v___jp_360_:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_361_ = l_Lean_Name_str___override(v_res_348_, v_acc_349_);
v___x_362_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_363_ = lean_unsigned_to_nat(1u);
v___x_364_ = lean_nat_shiftr(v_ucount_350_, v___x_363_);
lean_dec(v_ucount_350_);
v___x_365_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_364_, v___x_362_);
v___x_366_ = lean_string_push(v___x_365_, v_ch_353_);
v_p_u2080_347_ = v_p_354_;
v_res_348_ = v___x_361_;
v_acc_349_ = v___x_366_;
v_ucount_350_ = v___x_359_;
goto _start;
}
v___jp_368_:
{
uint32_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 85;
v___x_370_ = lean_uint32_dec_eq(v_ch_353_, v___x_369_);
if (v___x_370_ == 0)
{
goto v___jp_360_;
}
else
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = lean_unsigned_to_nat(8u);
v___x_372_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v___x_371_, v_s_346_, v_p_354_, v___x_359_);
if (lean_obj_tag(v___x_372_) == 1)
{
lean_object* v_val_373_; lean_object* v_fst_374_; lean_object* v_snd_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v_acc_378_; uint32_t v___x_379_; lean_object* v___x_380_; 
v_val_373_ = lean_ctor_get(v___x_372_, 0);
lean_inc(v_val_373_);
lean_dec_ref_known(v___x_372_, 1);
v_fst_374_ = lean_ctor_get(v_val_373_, 0);
lean_inc(v_fst_374_);
v_snd_375_ = lean_ctor_get(v_val_373_, 1);
lean_inc(v_snd_375_);
lean_dec(v_val_373_);
v___x_376_ = lean_unsigned_to_nat(1u);
v___x_377_ = lean_nat_shiftr(v_ucount_350_, v___x_376_);
lean_dec(v_ucount_350_);
v_acc_378_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_377_, v_acc_349_);
v___x_379_ = l_Char_ofNat(v_snd_375_);
lean_dec(v_snd_375_);
v___x_380_ = lean_string_push(v_acc_378_, v___x_379_);
v_p_u2080_347_ = v_fst_374_;
v_acc_349_ = v___x_380_;
v_ucount_350_ = v___x_359_;
goto _start;
}
else
{
lean_dec(v___x_372_);
goto v___jp_360_;
}
}
}
v___jp_382_:
{
uint32_t v___x_383_; uint8_t v___x_384_; 
v___x_383_ = 117;
v___x_384_ = lean_uint32_dec_eq(v_ch_353_, v___x_383_);
if (v___x_384_ == 0)
{
goto v___jp_368_;
}
else
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = lean_unsigned_to_nat(4u);
v___x_386_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v___x_385_, v_s_346_, v_p_354_, v___x_359_);
if (lean_obj_tag(v___x_386_) == 1)
{
lean_object* v_val_387_; lean_object* v_fst_388_; lean_object* v_snd_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v_acc_392_; uint32_t v___x_393_; lean_object* v___x_394_; 
v_val_387_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_val_387_);
lean_dec_ref_known(v___x_386_, 1);
v_fst_388_ = lean_ctor_get(v_val_387_, 0);
lean_inc(v_fst_388_);
v_snd_389_ = lean_ctor_get(v_val_387_, 1);
lean_inc(v_snd_389_);
lean_dec(v_val_387_);
v___x_390_ = lean_unsigned_to_nat(1u);
v___x_391_ = lean_nat_shiftr(v_ucount_350_, v___x_390_);
lean_dec(v_ucount_350_);
v_acc_392_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_391_, v_acc_349_);
v___x_393_ = l_Char_ofNat(v_snd_389_);
lean_dec(v_snd_389_);
v___x_394_ = lean_string_push(v_acc_392_, v___x_393_);
v_p_u2080_347_ = v_fst_388_;
v_acc_349_ = v___x_394_;
v_ucount_350_ = v___x_359_;
goto _start;
}
else
{
lean_dec(v___x_386_);
goto v___jp_368_;
}
}
}
v___jp_396_:
{
uint32_t v___x_397_; uint8_t v___x_398_; 
v___x_397_ = 120;
v___x_398_ = lean_uint32_dec_eq(v_ch_353_, v___x_397_);
if (v___x_398_ == 0)
{
goto v___jp_382_;
}
else
{
lean_object* v___x_399_; 
v___x_399_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v___x_357_, v_s_346_, v_p_354_, v___x_359_);
if (lean_obj_tag(v___x_399_) == 1)
{
lean_object* v_val_400_; lean_object* v_fst_401_; lean_object* v_snd_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v_acc_405_; uint32_t v___x_406_; lean_object* v___x_407_; 
v_val_400_ = lean_ctor_get(v___x_399_, 0);
lean_inc(v_val_400_);
lean_dec_ref_known(v___x_399_, 1);
v_fst_401_ = lean_ctor_get(v_val_400_, 0);
lean_inc(v_fst_401_);
v_snd_402_ = lean_ctor_get(v_val_400_, 1);
lean_inc(v_snd_402_);
lean_dec(v_val_400_);
v___x_403_ = lean_unsigned_to_nat(1u);
v___x_404_ = lean_nat_shiftr(v_ucount_350_, v___x_403_);
lean_dec(v_ucount_350_);
v_acc_405_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_404_, v_acc_349_);
v___x_406_ = l_Char_ofNat(v_snd_402_);
lean_dec(v_snd_402_);
v___x_407_ = lean_string_push(v_acc_405_, v___x_406_);
v_p_u2080_347_ = v_fst_401_;
v_acc_349_ = v___x_407_;
v_ucount_350_ = v___x_359_;
goto _start;
}
else
{
lean_dec(v___x_399_);
goto v___jp_382_;
}
}
}
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = lean_unsigned_to_nat(1u);
v___x_435_ = lean_nat_add(v_ucount_350_, v___x_434_);
lean_dec(v_ucount_350_);
v_p_u2080_347_ = v_p_354_;
v_ucount_350_ = v___x_435_;
goto _start;
}
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
lean_dec(v_p_u2080_347_);
v___x_437_ = lean_unsigned_to_nat(1u);
v___x_438_ = lean_nat_shiftr(v_ucount_350_, v___x_437_);
lean_dec(v_ucount_350_);
v___x_439_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_438_, v_acc_349_);
v___x_440_ = l_Lean_Name_str___override(v_res_348_, v___x_439_);
return v___x_440_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(lean_object* v_s_441_, lean_object* v_p_442_, lean_object* v_res_443_){
_start:
{
lean_object* v___x_444_; uint8_t v_decide_445_; 
v___x_444_ = lean_string_utf8_byte_size(v_s_441_);
v_decide_445_ = lean_nat_dec_eq(v_p_442_, v___x_444_);
if (v_decide_445_ == 0)
{
uint32_t v_ch_446_; lean_object* v_p_447_; uint32_t v___x_463_; uint8_t v___x_464_; 
v_ch_446_ = lean_string_utf8_get_fast(v_s_441_, v_p_442_);
v_p_447_ = lean_string_utf8_next_fast(v_s_441_, v_p_442_);
v___x_463_ = 48;
v___x_464_ = lean_uint32_dec_le(v___x_463_, v_ch_446_);
if (v___x_464_ == 0)
{
goto v___jp_453_;
}
else
{
uint32_t v___x_465_; uint8_t v___x_466_; 
v___x_465_ = 57;
v___x_466_ = lean_uint32_dec_le(v_ch_446_, v___x_465_);
if (v___x_466_ == 0)
{
goto v___jp_453_;
}
else
{
uint8_t v___x_467_; 
v___x_467_ = lean_uint32_dec_eq(v_ch_446_, v___x_463_);
if (v___x_467_ == 0)
{
goto v___jp_448_;
}
else
{
uint8_t v_decide_468_; 
v_decide_468_ = lean_nat_dec_eq(v_p_447_, v___x_444_);
if (v_decide_468_ == 0)
{
uint32_t v___x_469_; uint8_t v___x_470_; 
v___x_469_ = lean_string_utf8_get_fast(v_s_441_, v_p_447_);
v___x_470_ = lean_uint32_dec_eq(v___x_469_, v___x_463_);
if (v___x_470_ == 0)
{
goto v___jp_448_;
}
else
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_471_ = lean_string_utf8_next_fast(v_s_441_, v_p_447_);
v___x_472_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_473_ = lean_unsigned_to_nat(0u);
v___x_474_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_441_, v___x_471_, v_res_443_, v___x_472_, v___x_473_);
return v___x_474_;
}
}
else
{
goto v___jp_448_;
}
}
}
}
v___jp_448_:
{
uint32_t v___x_449_; uint32_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = 48;
v___x_450_ = lean_uint32_sub(v_ch_446_, v___x_449_);
v___x_451_ = lean_uint32_to_nat(v___x_450_);
v___x_452_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(v_s_441_, v_p_447_, v_res_443_, v___x_451_);
return v___x_452_;
}
v___jp_453_:
{
uint32_t v___x_454_; uint8_t v___x_455_; 
v___x_454_ = 95;
v___x_455_ = lean_uint32_dec_eq(v_ch_446_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_456_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_457_ = lean_string_push(v___x_456_, v_ch_446_);
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_441_, v_p_447_, v_res_443_, v___x_457_, v___x_458_);
return v___x_459_;
}
else
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_460_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_441_, v_p_447_, v_res_443_, v___x_460_, v___x_461_);
return v___x_462_;
}
}
}
else
{
return v_res_443_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(lean_object* v_s_475_, lean_object* v_p_476_, lean_object* v_res_477_, lean_object* v_n_478_){
_start:
{
lean_object* v___x_479_; uint8_t v_decide_480_; 
v___x_479_ = lean_string_utf8_byte_size(v_s_475_);
v_decide_480_ = lean_nat_dec_eq(v_p_476_, v___x_479_);
if (v_decide_480_ == 0)
{
uint32_t v_ch_481_; lean_object* v_p_482_; uint32_t v___x_488_; uint8_t v___x_489_; 
v_ch_481_ = lean_string_utf8_get_fast(v_s_475_, v_p_476_);
v_p_482_ = lean_string_utf8_next_fast(v_s_475_, v_p_476_);
lean_dec(v_p_476_);
v___x_488_ = 48;
v___x_489_ = lean_uint32_dec_le(v___x_488_, v_ch_481_);
if (v___x_489_ == 0)
{
goto v___jp_483_;
}
else
{
uint32_t v___x_490_; uint8_t v___x_491_; 
v___x_490_ = 57;
v___x_491_ = lean_uint32_dec_le(v_ch_481_, v___x_490_);
if (v___x_491_ == 0)
{
goto v___jp_483_;
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; uint32_t v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_492_ = lean_unsigned_to_nat(10u);
v___x_493_ = lean_nat_mul(v_n_478_, v___x_492_);
lean_dec(v_n_478_);
v___x_494_ = lean_uint32_sub(v_ch_481_, v___x_488_);
v___x_495_ = lean_uint32_to_nat(v___x_494_);
v___x_496_ = lean_nat_add(v___x_493_, v___x_495_);
lean_dec(v___x_495_);
lean_dec(v___x_493_);
v_p_476_ = v_p_482_;
v_n_478_ = v___x_496_;
goto _start;
}
}
v___jp_483_:
{
lean_object* v_res_484_; uint8_t v_decide_485_; 
v_res_484_ = l_Lean_Name_num___override(v_res_477_, v_n_478_);
v_decide_485_ = lean_nat_dec_eq(v_p_482_, v___x_479_);
if (v_decide_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = lean_string_utf8_next_fast(v_s_475_, v_p_482_);
v___x_487_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(v_s_475_, v___x_486_, v_res_484_);
return v___x_487_;
}
else
{
return v_res_484_;
}
}
}
else
{
lean_object* v___x_498_; 
lean_dec(v_p_476_);
v___x_498_ = l_Lean_Name_num___override(v_res_477_, v_n_478_);
return v___x_498_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum___boxed(lean_object* v_s_499_, lean_object* v_p_500_, lean_object* v_res_501_, lean_object* v_n_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(v_s_499_, v_p_500_, v_res_501_, v_n_502_);
lean_dec_ref(v_s_499_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart___boxed(lean_object* v_s_504_, lean_object* v_p_505_, lean_object* v_res_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(v_s_504_, v_p_505_, v_res_506_);
lean_dec(v_p_505_);
lean_dec_ref(v_s_504_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux___boxed(lean_object* v_s_508_, lean_object* v_p_u2080_509_, lean_object* v_res_510_, lean_object* v_acc_511_, lean_object* v_ucount_512_){
_start:
{
lean_object* v_res_513_; 
v_res_513_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_508_, v_p_u2080_509_, v_res_510_, v_acc_511_, v_ucount_512_);
lean_dec_ref(v_s_508_);
return v_res_513_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_514_; lean_object* v___x_515_; 
v___x_514_ = 120;
v___x_515_ = lean_box_uint32(v___x_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg(uint32_t v_ch_516_, lean_object* v_x_517_, lean_object* v_h__1_518_, lean_object* v_h__2_519_){
_start:
{
uint32_t v___x_520_; uint8_t v___x_521_; 
v___x_520_ = 120;
v___x_521_ = lean_uint32_dec_eq(v_ch_516_, v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; lean_object* v___x_523_; 
lean_dec(v_h__1_518_);
v___x_522_ = lean_box_uint32(v_ch_516_);
v___x_523_ = lean_apply_4(v_h__2_519_, v___x_522_, v_x_517_, lean_box(0), lean_box(0));
return v___x_523_;
}
else
{
if (lean_obj_tag(v_x_517_) == 1)
{
lean_object* v_val_524_; lean_object* v_fst_525_; lean_object* v_snd_526_; lean_object* v___x_527_; 
lean_dec(v_h__2_519_);
v_val_524_ = lean_ctor_get(v_x_517_, 0);
lean_inc(v_val_524_);
lean_dec_ref_known(v_x_517_, 1);
v_fst_525_ = lean_ctor_get(v_val_524_, 0);
lean_inc(v_fst_525_);
v_snd_526_ = lean_ctor_get(v_val_524_, 1);
lean_inc(v_snd_526_);
lean_dec(v_val_524_);
v___x_527_ = lean_apply_3(v_h__1_518_, v_fst_525_, v_snd_526_, lean_box(0));
return v___x_527_;
}
else
{
lean_object* v___x_528_; lean_object* v___x_529_; 
lean_dec(v_h__1_518_);
v___x_528_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1;
v___x_529_ = lean_apply_4(v_h__2_519_, v___x_528_, v_x_517_, lean_box(0), lean_box(0));
return v___x_529_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed(lean_object* v_ch_530_, lean_object* v_x_531_, lean_object* v_h__1_532_, lean_object* v_h__2_533_){
_start:
{
uint32_t v_ch_87__boxed_534_; lean_object* v_res_535_; 
v_ch_87__boxed_534_ = lean_unbox_uint32(v_ch_530_);
lean_dec(v_ch_530_);
v_res_535_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg(v_ch_87__boxed_534_, v_x_531_, v_h__1_532_, v_h__2_533_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter(lean_object* v_s_536_, lean_object* v_motive_537_, uint32_t v_ch_538_, lean_object* v_x_539_, lean_object* v_h__1_540_, lean_object* v_h__2_541_){
_start:
{
uint32_t v___x_542_; uint8_t v___x_543_; 
v___x_542_ = 120;
v___x_543_ = lean_uint32_dec_eq(v_ch_538_, v___x_542_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; lean_object* v___x_545_; 
lean_dec(v_h__1_540_);
v___x_544_ = lean_box_uint32(v_ch_538_);
v___x_545_ = lean_apply_4(v_h__2_541_, v___x_544_, v_x_539_, lean_box(0), lean_box(0));
return v___x_545_;
}
else
{
if (lean_obj_tag(v_x_539_) == 1)
{
lean_object* v_val_546_; lean_object* v_fst_547_; lean_object* v_snd_548_; lean_object* v___x_549_; 
lean_dec(v_h__2_541_);
v_val_546_ = lean_ctor_get(v_x_539_, 0);
lean_inc(v_val_546_);
lean_dec_ref_known(v_x_539_, 1);
v_fst_547_ = lean_ctor_get(v_val_546_, 0);
lean_inc(v_fst_547_);
v_snd_548_ = lean_ctor_get(v_val_546_, 1);
lean_inc(v_snd_548_);
lean_dec(v_val_546_);
v___x_549_ = lean_apply_3(v_h__1_540_, v_fst_547_, v_snd_548_, lean_box(0));
return v___x_549_;
}
else
{
lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec(v_h__1_540_);
v___x_550_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1;
v___x_551_ = lean_apply_4(v_h__2_541_, v___x_550_, v_x_539_, lean_box(0), lean_box(0));
return v___x_551_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___boxed(lean_object* v_s_552_, lean_object* v_motive_553_, lean_object* v_ch_554_, lean_object* v_x_555_, lean_object* v_h__1_556_, lean_object* v_h__2_557_){
_start:
{
uint32_t v_ch_117__boxed_558_; lean_object* v_res_559_; 
v_ch_117__boxed_558_ = lean_unbox_uint32(v_ch_554_);
lean_dec(v_ch_554_);
v_res_559_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter(v_s_552_, v_motive_553_, v_ch_117__boxed_558_, v_x_555_, v_h__1_556_, v_h__2_557_);
lean_dec_ref(v_s_552_);
return v_res_559_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_560_; lean_object* v___x_561_; 
v___x_560_ = 117;
v___x_561_ = lean_box_uint32(v___x_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg(uint32_t v_ch_562_, lean_object* v_x_563_, lean_object* v_h__1_564_, lean_object* v_h__2_565_){
_start:
{
uint32_t v___x_566_; uint8_t v___x_567_; 
v___x_566_ = 117;
v___x_567_ = lean_uint32_dec_eq(v_ch_562_, v___x_566_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; lean_object* v___x_569_; 
lean_dec(v_h__1_564_);
v___x_568_ = lean_box_uint32(v_ch_562_);
v___x_569_ = lean_apply_4(v_h__2_565_, v___x_568_, v_x_563_, lean_box(0), lean_box(0));
return v___x_569_;
}
else
{
if (lean_obj_tag(v_x_563_) == 1)
{
lean_object* v_val_570_; lean_object* v_fst_571_; lean_object* v_snd_572_; lean_object* v___x_573_; 
lean_dec(v_h__2_565_);
v_val_570_ = lean_ctor_get(v_x_563_, 0);
lean_inc(v_val_570_);
lean_dec_ref_known(v_x_563_, 1);
v_fst_571_ = lean_ctor_get(v_val_570_, 0);
lean_inc(v_fst_571_);
v_snd_572_ = lean_ctor_get(v_val_570_, 1);
lean_inc(v_snd_572_);
lean_dec(v_val_570_);
v___x_573_ = lean_apply_3(v_h__1_564_, v_fst_571_, v_snd_572_, lean_box(0));
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; 
lean_dec(v_h__1_564_);
v___x_574_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1;
v___x_575_ = lean_apply_4(v_h__2_565_, v___x_574_, v_x_563_, lean_box(0), lean_box(0));
return v___x_575_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed(lean_object* v_ch_576_, lean_object* v_x_577_, lean_object* v_h__1_578_, lean_object* v_h__2_579_){
_start:
{
uint32_t v_ch_87__boxed_580_; lean_object* v_res_581_; 
v_ch_87__boxed_580_ = lean_unbox_uint32(v_ch_576_);
lean_dec(v_ch_576_);
v_res_581_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg(v_ch_87__boxed_580_, v_x_577_, v_h__1_578_, v_h__2_579_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter(lean_object* v_s_582_, lean_object* v_motive_583_, uint32_t v_ch_584_, lean_object* v_x_585_, lean_object* v_h__1_586_, lean_object* v_h__2_587_){
_start:
{
uint32_t v___x_588_; uint8_t v___x_589_; 
v___x_588_ = 117;
v___x_589_ = lean_uint32_dec_eq(v_ch_584_, v___x_588_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; 
lean_dec(v_h__1_586_);
v___x_590_ = lean_box_uint32(v_ch_584_);
v___x_591_ = lean_apply_4(v_h__2_587_, v___x_590_, v_x_585_, lean_box(0), lean_box(0));
return v___x_591_;
}
else
{
if (lean_obj_tag(v_x_585_) == 1)
{
lean_object* v_val_592_; lean_object* v_fst_593_; lean_object* v_snd_594_; lean_object* v___x_595_; 
lean_dec(v_h__2_587_);
v_val_592_ = lean_ctor_get(v_x_585_, 0);
lean_inc(v_val_592_);
lean_dec_ref_known(v_x_585_, 1);
v_fst_593_ = lean_ctor_get(v_val_592_, 0);
lean_inc(v_fst_593_);
v_snd_594_ = lean_ctor_get(v_val_592_, 1);
lean_inc(v_snd_594_);
lean_dec(v_val_592_);
v___x_595_ = lean_apply_3(v_h__1_586_, v_fst_593_, v_snd_594_, lean_box(0));
return v___x_595_;
}
else
{
lean_object* v___x_596_; lean_object* v___x_597_; 
lean_dec(v_h__1_586_);
v___x_596_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1;
v___x_597_ = lean_apply_4(v_h__2_587_, v___x_596_, v_x_585_, lean_box(0), lean_box(0));
return v___x_597_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___boxed(lean_object* v_s_598_, lean_object* v_motive_599_, lean_object* v_ch_600_, lean_object* v_x_601_, lean_object* v_h__1_602_, lean_object* v_h__2_603_){
_start:
{
uint32_t v_ch_117__boxed_604_; lean_object* v_res_605_; 
v_ch_117__boxed_604_ = lean_unbox_uint32(v_ch_600_);
lean_dec(v_ch_600_);
v_res_605_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter(v_s_598_, v_motive_599_, v_ch_117__boxed_604_, v_x_601_, v_h__1_602_, v_h__2_603_);
lean_dec_ref(v_s_598_);
return v_res_605_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_606_; lean_object* v___x_607_; 
v___x_606_ = 85;
v___x_607_ = lean_box_uint32(v___x_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg(uint32_t v_ch_608_, lean_object* v_x_609_, lean_object* v_h__1_610_, lean_object* v_h__2_611_){
_start:
{
uint32_t v___x_612_; uint8_t v___x_613_; 
v___x_612_ = 85;
v___x_613_ = lean_uint32_dec_eq(v_ch_608_, v___x_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; lean_object* v___x_615_; 
lean_dec(v_h__1_610_);
v___x_614_ = lean_box_uint32(v_ch_608_);
v___x_615_ = lean_apply_4(v_h__2_611_, v___x_614_, v_x_609_, lean_box(0), lean_box(0));
return v___x_615_;
}
else
{
if (lean_obj_tag(v_x_609_) == 1)
{
lean_object* v_val_616_; lean_object* v_fst_617_; lean_object* v_snd_618_; lean_object* v___x_619_; 
lean_dec(v_h__2_611_);
v_val_616_ = lean_ctor_get(v_x_609_, 0);
lean_inc(v_val_616_);
lean_dec_ref_known(v_x_609_, 1);
v_fst_617_ = lean_ctor_get(v_val_616_, 0);
lean_inc(v_fst_617_);
v_snd_618_ = lean_ctor_get(v_val_616_, 1);
lean_inc(v_snd_618_);
lean_dec(v_val_616_);
v___x_619_ = lean_apply_3(v_h__1_610_, v_fst_617_, v_snd_618_, lean_box(0));
return v___x_619_;
}
else
{
lean_object* v___x_620_; lean_object* v___x_621_; 
lean_dec(v_h__1_610_);
v___x_620_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1;
v___x_621_ = lean_apply_4(v_h__2_611_, v___x_620_, v_x_609_, lean_box(0), lean_box(0));
return v___x_621_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed(lean_object* v_ch_622_, lean_object* v_x_623_, lean_object* v_h__1_624_, lean_object* v_h__2_625_){
_start:
{
uint32_t v_ch_87__boxed_626_; lean_object* v_res_627_; 
v_ch_87__boxed_626_ = lean_unbox_uint32(v_ch_622_);
lean_dec(v_ch_622_);
v_res_627_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg(v_ch_87__boxed_626_, v_x_623_, v_h__1_624_, v_h__2_625_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter(lean_object* v_s_628_, lean_object* v_motive_629_, uint32_t v_ch_630_, lean_object* v_x_631_, lean_object* v_h__1_632_, lean_object* v_h__2_633_){
_start:
{
uint32_t v___x_634_; uint8_t v___x_635_; 
v___x_634_ = 85;
v___x_635_ = lean_uint32_dec_eq(v_ch_630_, v___x_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___x_637_; 
lean_dec(v_h__1_632_);
v___x_636_ = lean_box_uint32(v_ch_630_);
v___x_637_ = lean_apply_4(v_h__2_633_, v___x_636_, v_x_631_, lean_box(0), lean_box(0));
return v___x_637_;
}
else
{
if (lean_obj_tag(v_x_631_) == 1)
{
lean_object* v_val_638_; lean_object* v_fst_639_; lean_object* v_snd_640_; lean_object* v___x_641_; 
lean_dec(v_h__2_633_);
v_val_638_ = lean_ctor_get(v_x_631_, 0);
lean_inc(v_val_638_);
lean_dec_ref_known(v_x_631_, 1);
v_fst_639_ = lean_ctor_get(v_val_638_, 0);
lean_inc(v_fst_639_);
v_snd_640_ = lean_ctor_get(v_val_638_, 1);
lean_inc(v_snd_640_);
lean_dec(v_val_638_);
v___x_641_ = lean_apply_3(v_h__1_632_, v_fst_639_, v_snd_640_, lean_box(0));
return v___x_641_;
}
else
{
lean_object* v___x_642_; lean_object* v___x_643_; 
lean_dec(v_h__1_632_);
v___x_642_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1;
v___x_643_ = lean_apply_4(v_h__2_633_, v___x_642_, v_x_631_, lean_box(0), lean_box(0));
return v___x_643_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___boxed(lean_object* v_s_644_, lean_object* v_motive_645_, lean_object* v_ch_646_, lean_object* v_x_647_, lean_object* v_h__1_648_, lean_object* v_h__2_649_){
_start:
{
uint32_t v_ch_117__boxed_650_; lean_object* v_res_651_; 
v_ch_117__boxed_650_ = lean_unbox_uint32(v_ch_646_);
lean_dec(v_ch_646_);
v_res_651_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter(v_s_644_, v_motive_645_, v_ch_117__boxed_650_, v_x_647_, v_h__1_648_, v_h__2_649_);
lean_dec_ref(v_s_644_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle(lean_object* v_s_652_){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_653_ = lean_unsigned_to_nat(0u);
v___x_654_ = lean_box(0);
v___x_655_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(v_s_652_, v___x_653_, v___x_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle___boxed(lean_object* v_s_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_Name_demangle(v_s_656_);
lean_dec_ref(v_s_656_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle_x3f(lean_object* v_s_658_){
_start:
{
lean_object* v_n_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v_n_659_ = l_Lean_Name_demangle(v_s_658_);
v___x_660_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_n_659_);
v___x_661_ = lean_string_dec_eq(v___x_660_, v_s_658_);
lean_dec_ref(v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; 
lean_dec(v_n_659_);
v___x_662_ = lean_box(0);
return v___x_662_;
}
else
{
lean_object* v___x_663_; 
v___x_663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_663_, 0, v_n_659_);
return v___x_663_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle_x3f___boxed(lean_object* v_s_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Lean_Name_demangle_x3f(v_s_664_);
lean_dec_ref(v_s_664_);
return v_res_665_;
}
}
lean_object* runtime_initialize_Lean_Setup(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_FindPos(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_NameMangling(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Setup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1 = _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1();
lean_mark_persistent(l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__6_splitter___redArg___boxed__const__1);
l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1 = _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1();
lean_mark_persistent(l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__4_splitter___redArg___boxed__const__1);
l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1 = _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1();
lean_mark_persistent(l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_NameMangling(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Setup(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_FindPos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_NameMangling(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Setup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NameMangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_NameMangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_NameMangling(builtin);
}
#ifdef __cplusplus
}
#endif
