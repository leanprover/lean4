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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_00"};
static const lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1 = (const lean_object*)&l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "00"};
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg(uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___redArg(lean_object* v_n_182_, lean_object* v_h__1_183_, lean_object* v_h__2_184_){
_start:
{
lean_object* v_zero_185_; uint8_t v_isZero_186_; 
v_zero_185_ = lean_unsigned_to_nat(0u);
v_isZero_186_ = lean_nat_dec_eq(v_n_182_, v_zero_185_);
if (v_isZero_186_ == 1)
{
lean_object* v___x_187_; lean_object* v___x_188_; 
lean_dec(v_h__2_184_);
v___x_187_ = lean_box(0);
v___x_188_ = lean_apply_1(v_h__1_183_, v___x_187_);
return v___x_188_;
}
else
{
lean_object* v_one_189_; lean_object* v_n_190_; lean_object* v___x_191_; 
lean_dec(v_h__1_183_);
v_one_189_ = lean_unsigned_to_nat(1u);
v_n_190_ = lean_nat_sub(v_n_182_, v_one_189_);
v___x_191_ = lean_apply_1(v_h__2_184_, v_n_190_);
return v___x_191_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___redArg___boxed(lean_object* v_n_192_, lean_object* v_h__1_193_, lean_object* v_h__2_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___redArg(v_n_192_, v_h__1_193_, v_h__2_194_);
lean_dec(v_n_192_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter(lean_object* v_motive_196_, lean_object* v_n_197_, lean_object* v_h__1_198_, lean_object* v_h__2_199_){
_start:
{
lean_object* v_zero_200_; uint8_t v_isZero_201_; 
v_zero_200_ = lean_unsigned_to_nat(0u);
v_isZero_201_ = lean_nat_dec_eq(v_n_197_, v_zero_200_);
if (v_isZero_201_ == 1)
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec(v_h__2_199_);
v___x_202_ = lean_box(0);
v___x_203_ = lean_apply_1(v_h__1_198_, v___x_202_);
return v___x_203_;
}
else
{
lean_object* v_one_204_; lean_object* v_n_205_; lean_object* v___x_206_; 
lean_dec(v_h__1_198_);
v_one_204_ = lean_unsigned_to_nat(1u);
v_n_205_ = lean_nat_sub(v_n_197_, v_one_204_);
v___x_206_ = lean_apply_1(v_h__2_199_, v_n_205_);
return v___x_206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter___boxed(lean_object* v_motive_207_, lean_object* v_n_208_, lean_object* v_h__1_209_, lean_object* v_h__2_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l___private_Lean_Compiler_NameMangling_0__String_pushHex_match__1_splitter(v_motive_207_, v_n_208_, v_h__1_209_, v_h__2_210_);
lean_dec(v_n_208_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f_match__1_splitter___redArg(lean_object* v_x_212_, lean_object* v_h__1_213_, lean_object* v_h__2_214_){
_start:
{
if (lean_obj_tag(v_x_212_) == 0)
{
lean_object* v___x_215_; lean_object* v___x_216_; 
lean_dec(v_h__1_213_);
v___x_215_ = lean_box(0);
v___x_216_ = lean_apply_1(v_h__2_214_, v___x_215_);
return v___x_216_;
}
else
{
lean_object* v_val_217_; lean_object* v___x_218_; 
lean_dec(v_h__2_214_);
v_val_217_ = lean_ctor_get(v_x_212_, 0);
lean_inc(v_val_217_);
lean_dec_ref_known(v_x_212_, 1);
v___x_218_ = lean_apply_1(v_h__1_213_, v_val_217_);
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f_match__1_splitter(lean_object* v_motive_219_, lean_object* v_x_220_, lean_object* v_h__1_221_, lean_object* v_h__2_222_){
_start:
{
if (lean_obj_tag(v_x_220_) == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec(v_h__1_221_);
v___x_223_ = lean_box(0);
v___x_224_ = lean_apply_1(v_h__2_222_, v___x_223_);
return v___x_224_;
}
else
{
lean_object* v_val_225_; lean_object* v___x_226_; 
lean_dec(v_h__2_222_);
v_val_225_ = lean_ctor_get(v_x_220_, 0);
lean_inc(v_val_225_);
lean_dec_ref_known(v_x_220_, 1);
v___x_226_ = lean_apply_1(v_h__1_221_, v_val_225_);
return v___x_226_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(lean_object* v_s_227_, lean_object* v_p_228_){
_start:
{
lean_object* v___x_229_; uint8_t v_decide_230_; 
v___x_229_ = lean_string_utf8_byte_size(v_s_227_);
v_decide_230_ = lean_nat_dec_eq(v_p_228_, v___x_229_);
if (v_decide_230_ == 0)
{
uint32_t v_b_231_; uint32_t v___x_232_; uint8_t v___x_233_; 
v_b_231_ = lean_string_utf8_get_fast(v_s_227_, v_p_228_);
v___x_232_ = 95;
v___x_233_ = lean_uint32_dec_eq(v_b_231_, v___x_232_);
if (v___x_233_ == 0)
{
uint32_t v___x_234_; uint8_t v___x_235_; 
v___x_234_ = 120;
v___x_235_ = lean_uint32_dec_eq(v_b_231_, v___x_234_);
if (v___x_235_ == 0)
{
uint32_t v___x_236_; uint8_t v___x_237_; 
v___x_236_ = 117;
v___x_237_ = lean_uint32_dec_eq(v_b_231_, v___x_236_);
if (v___x_237_ == 0)
{
uint32_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = 85;
v___x_239_ = lean_uint32_dec_eq(v_b_231_, v___x_238_);
if (v___x_239_ == 0)
{
uint32_t v___x_240_; uint8_t v___x_241_; 
lean_dec(v_p_228_);
v___x_240_ = 48;
v___x_241_ = lean_uint32_dec_le(v___x_240_, v_b_231_);
if (v___x_241_ == 0)
{
return v___x_239_;
}
else
{
uint32_t v___x_242_; uint8_t v___x_243_; 
v___x_242_ = 57;
v___x_243_ = lean_uint32_dec_le(v_b_231_, v___x_242_);
return v___x_243_;
}
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; 
v___x_244_ = lean_unsigned_to_nat(8u);
v___x_245_ = lean_string_utf8_next_fast(v_s_227_, v_p_228_);
lean_dec(v_p_228_);
v___x_246_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v___x_244_, v_s_227_, v___x_245_);
return v___x_246_;
}
}
else
{
lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v___x_249_; 
v___x_247_ = lean_unsigned_to_nat(4u);
v___x_248_ = lean_string_utf8_next_fast(v_s_227_, v_p_228_);
lean_dec(v_p_228_);
v___x_249_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v___x_247_, v_s_227_, v___x_248_);
return v___x_249_;
}
}
else
{
lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_250_ = lean_unsigned_to_nat(2u);
v___x_251_ = lean_string_utf8_next_fast(v_s_227_, v_p_228_);
lean_dec(v_p_228_);
v___x_252_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkLowerHex(v___x_250_, v_s_227_, v___x_251_);
return v___x_252_;
}
}
else
{
lean_object* v___x_253_; 
v___x_253_ = lean_string_utf8_next_fast(v_s_227_, v_p_228_);
lean_dec(v_p_228_);
v_p_228_ = v___x_253_;
goto _start;
}
}
else
{
lean_dec(v_p_228_);
return v_decide_230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation___boxed(lean_object* v_s_255_, lean_object* v_p_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(v_s_255_, v_p_256_);
lean_dec_ref(v_s_255_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(lean_object* v_prev_259_, lean_object* v_next_260_){
_start:
{
if (lean_obj_tag(v_prev_259_) == 1)
{
lean_object* v_str_264_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v_decide_267_; 
v_str_264_ = lean_ctor_get(v_prev_259_, 1);
v___x_265_ = lean_string_utf8_byte_size(v_str_264_);
v___x_266_ = lean_unsigned_to_nat(0u);
v_decide_267_ = lean_nat_dec_eq(v___x_265_, v___x_266_);
if (v_decide_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint32_t v___x_272_; uint32_t v___x_273_; uint8_t v___x_274_; 
lean_inc_ref(v_str_264_);
v___x_268_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_268_, 0, v_str_264_);
lean_ctor_set(v___x_268_, 1, v___x_266_);
lean_ctor_set(v___x_268_, 2, v___x_265_);
v___x_269_ = lean_unsigned_to_nat(1u);
v___x_270_ = lean_nat_sub(v___x_265_, v___x_269_);
v___x_271_ = l_String_Slice_posLE(v___x_268_, v___x_270_);
lean_dec_ref_known(v___x_268_, 3);
v___x_272_ = lean_string_utf8_get_fast(v_str_264_, v___x_271_);
lean_dec(v___x_271_);
v___x_273_ = 95;
v___x_274_ = lean_uint32_dec_eq(v___x_272_, v___x_273_);
if (v___x_274_ == 0)
{
goto v___jp_261_;
}
else
{
return v___x_274_;
}
}
else
{
goto v___jp_261_;
}
}
else
{
goto v___jp_261_;
}
v___jp_261_:
{
lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(v_next_260_, v___x_262_);
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation___boxed(lean_object* v_prev_275_, lean_object* v_next_276_){
_start:
{
uint8_t v_res_277_; lean_object* v_r_278_; 
v_res_277_ = l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(v_prev_275_, v_next_276_);
lean_dec_ref(v_next_276_);
lean_dec(v_prev_275_);
v_r_278_ = lean_box(v_res_277_);
return v_r_278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(lean_object* v_x_282_){
_start:
{
switch(lean_obj_tag(v_x_282_))
{
case 0:
{
lean_object* v___x_283_; 
v___x_283_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
return v___x_283_;
}
case 1:
{
lean_object* v_pre_284_; lean_object* v_str_285_; lean_object* v_m_286_; lean_object* v___y_288_; lean_object* v___y_289_; 
v_pre_284_ = lean_ctor_get(v_x_282_, 0);
v_str_285_ = lean_ctor_get(v_x_282_, 1);
v_m_286_ = l_String_Internal_mangle(v_str_285_);
if (lean_obj_tag(v_pre_284_) == 0)
{
lean_object* v___x_297_; uint8_t v___x_298_; 
v___x_297_ = lean_unsigned_to_nat(0u);
v___x_298_ = l___private_Lean_Compiler_NameMangling_0__Lean_checkDisambiguation(v_m_286_, v___x_297_);
if (v___x_298_ == 0)
{
return v_m_286_;
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__2));
v___x_300_ = lean_string_append(v___x_299_, v_m_286_);
lean_dec_ref(v_m_286_);
return v___x_300_;
}
}
else
{
goto v___jp_292_;
}
v___jp_287_:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_string_append(v___y_288_, v___y_289_);
v___x_291_ = lean_string_append(v___x_290_, v_m_286_);
lean_dec_ref(v_m_286_);
return v___x_291_;
}
v___jp_292_:
{
lean_object* v_m1_293_; uint8_t v___x_294_; 
v_m1_293_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_pre_284_);
v___x_294_ = l___private_Lean_Compiler_NameMangling_0__Lean_needDisambiguation(v_pre_284_, v_m_286_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; 
v___x_295_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0));
v___y_288_ = v_m1_293_;
v___y_289_ = v___x_295_;
goto v___jp_287_;
}
else
{
lean_object* v___x_296_; 
v___x_296_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__1));
v___y_288_ = v_m1_293_;
v___y_289_ = v___x_296_;
goto v___jp_287_;
}
}
}
default: 
{
lean_object* v_pre_301_; lean_object* v_i_302_; 
v_pre_301_ = lean_ctor_get(v_x_282_, 0);
v_i_302_ = lean_ctor_get(v_x_282_, 1);
if (lean_obj_tag(v_pre_301_) == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_310_ = l_Nat_reprFast(v_i_302_);
v___x_311_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0));
v___x_312_ = lean_string_append(v___x_310_, v___x_311_);
return v___x_312_;
}
else
{
goto v___jp_303_;
}
v___jp_303_:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_304_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_pre_301_);
v___x_305_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0));
v___x_306_ = lean_string_append(v___x_304_, v___x_305_);
v___x_307_ = l_Nat_reprFast(v_i_302_);
v___x_308_ = lean_string_append(v___x_306_, v___x_307_);
lean_dec_ref(v___x_307_);
v___x_309_ = lean_string_append(v___x_308_, v___x_305_);
return v___x_309_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___boxed(lean_object* v_x_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_x_313_);
lean_dec(v_x_313_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_mangle(lean_object* v_n_315_, lean_object* v_pre_316_){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_n_315_);
v___x_318_ = lean_string_append(v_pre_316_, v___x_317_);
lean_dec_ref(v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_mangle___boxed(lean_object* v_n_319_, lean_object* v_pre_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_Name_mangle(v_n_319_, v_pre_320_);
lean_dec(v_n_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* lean_mk_mangled_boxed_name(lean_object* v_s_324_){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_328_ = lean_string_utf8_byte_size(v_s_324_);
v___x_329_ = lean_unsigned_to_nat(2u);
v___x_330_ = lean_nat_dec_le(v___x_329_, v___x_328_);
if (v___x_330_ == 0)
{
goto v___jp_325_;
}
else
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_331_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__String_mangleAux___closed__3));
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_nat_sub(v___x_328_, v___x_329_);
v___x_334_ = lean_string_memcmp(v_s_324_, v___x_331_, v___x_333_, v___x_332_, v___x_329_);
lean_dec(v___x_333_);
if (v___x_334_ == 0)
{
goto v___jp_325_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_335_ = ((lean_object*)(l_Lean_mkMangledBoxedName___closed__1));
v___x_336_ = lean_string_append(v_s_324_, v___x_335_);
return v___x_336_;
}
}
v___jp_325_:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = ((lean_object*)(l_Lean_mkMangledBoxedName___closed__0));
v___x_327_ = lean_string_append(v_s_324_, v___x_326_);
return v___x_327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationStem(lean_object* v_moduleName_337_, lean_object* v_pkg_x3f_338_){
_start:
{
if (lean_obj_tag(v_pkg_x3f_338_) == 0)
{
lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_339_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_340_ = l_Lean_Name_mangle(v_moduleName_337_, v___x_339_);
return v___x_340_;
}
else
{
lean_object* v_val_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v_val_341_ = lean_ctor_get(v_pkg_x3f_338_, 0);
v___x_342_ = l_String_Internal_mangle(v_val_341_);
v___x_343_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0));
v___x_344_ = lean_string_append(v___x_342_, v___x_343_);
v___x_345_ = l_Lean_Name_mangle(v_moduleName_337_, v___x_344_);
return v___x_345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationStem___boxed(lean_object* v_moduleName_346_, lean_object* v_pkg_x3f_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Lean_mkModuleInitializationStem(v_moduleName_346_, v_pkg_x3f_347_);
lean_dec(v_pkg_x3f_347_);
lean_dec(v_moduleName_346_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationPrefix(uint8_t v_phases_351_){
_start:
{
switch(v_phases_351_)
{
case 0:
{
lean_object* v___x_352_; 
v___x_352_ = ((lean_object*)(l_Lean_mkModuleInitializationPrefix___closed__0));
return v___x_352_;
}
case 1:
{
lean_object* v___x_353_; 
v___x_353_ = ((lean_object*)(l_Lean_mkModuleInitializationPrefix___closed__1));
return v___x_353_;
}
default: 
{
lean_object* v___x_354_; 
v___x_354_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
return v___x_354_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationPrefix___boxed(lean_object* v_phases_355_){
_start:
{
uint8_t v_phases_boxed_356_; lean_object* v_res_357_; 
v_phases_boxed_356_ = lean_unbox(v_phases_355_);
v_res_357_ = l_Lean_mkModuleInitializationPrefix(v_phases_boxed_356_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationFunctionName(lean_object* v_moduleName_359_, lean_object* v_pkg_x3f_360_, uint8_t v_phases_361_){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_362_ = l_Lean_mkModuleInitializationPrefix(v_phases_361_);
v___x_363_ = ((lean_object*)(l_Lean_mkModuleInitializationFunctionName___closed__0));
v___x_364_ = lean_string_append(v___x_362_, v___x_363_);
v___x_365_ = l_Lean_mkModuleInitializationStem(v_moduleName_359_, v_pkg_x3f_360_);
v___x_366_ = lean_string_append(v___x_364_, v___x_365_);
lean_dec_ref(v___x_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkModuleInitializationFunctionName___boxed(lean_object* v_moduleName_367_, lean_object* v_pkg_x3f_368_, lean_object* v_phases_369_){
_start:
{
uint8_t v_phases_boxed_370_; lean_object* v_res_371_; 
v_phases_boxed_370_ = lean_unbox(v_phases_369_);
v_res_371_ = l_Lean_mkModuleInitializationFunctionName(v_moduleName_367_, v_pkg_x3f_368_, v_phases_boxed_370_);
lean_dec(v_pkg_x3f_368_);
lean_dec(v_moduleName_367_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPackageSymbolPrefix(lean_object* v_pkg_x3f_374_){
_start:
{
if (lean_obj_tag(v_pkg_x3f_374_) == 0)
{
lean_object* v___x_375_; 
v___x_375_ = ((lean_object*)(l_Lean_mkPackageSymbolPrefix___closed__0));
return v___x_375_;
}
else
{
lean_object* v_val_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_val_376_ = lean_ctor_get(v_pkg_x3f_374_, 0);
v___x_377_ = ((lean_object*)(l_Lean_mkPackageSymbolPrefix___closed__1));
v___x_378_ = l_String_Internal_mangle(v_val_376_);
v___x_379_ = lean_string_append(v___x_377_, v___x_378_);
lean_dec_ref(v___x_378_);
v___x_380_ = ((lean_object*)(l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux___closed__0));
v___x_381_ = lean_string_append(v___x_379_, v___x_380_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkPackageSymbolPrefix___boxed(lean_object* v_pkg_x3f_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_mkPackageSymbolPrefix(v_pkg_x3f_382_);
lean_dec(v_pkg_x3f_382_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(lean_object* v_x_384_, lean_object* v_x_385_){
_start:
{
lean_object* v_zero_386_; uint8_t v_isZero_387_; 
v_zero_386_ = lean_unsigned_to_nat(0u);
v_isZero_387_ = lean_nat_dec_eq(v_x_384_, v_zero_386_);
if (v_isZero_387_ == 1)
{
lean_dec(v_x_384_);
return v_x_385_;
}
else
{
uint32_t v___x_388_; lean_object* v_one_389_; lean_object* v_n_390_; lean_object* v___x_391_; 
v___x_388_ = 95;
v_one_389_ = lean_unsigned_to_nat(1u);
v_n_390_ = lean_nat_sub(v_x_384_, v_one_389_);
lean_dec(v_x_384_);
v___x_391_ = lean_string_push(v_x_385_, v___x_388_);
v_x_384_ = v_n_390_;
v_x_385_ = v___x_391_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(lean_object* v_s_393_, lean_object* v_p_u2080_394_, lean_object* v_res_395_, lean_object* v_acc_396_, lean_object* v_ucount_397_){
_start:
{
lean_object* v___x_398_; uint8_t v_decide_399_; 
v___x_398_ = lean_string_utf8_byte_size(v_s_393_);
v_decide_399_ = lean_nat_dec_eq(v_p_u2080_394_, v___x_398_);
if (v_decide_399_ == 0)
{
uint32_t v_ch_400_; lean_object* v_p_401_; uint32_t v___x_402_; uint8_t v___x_403_; 
v_ch_400_ = lean_string_utf8_get_fast(v_s_393_, v_p_u2080_394_);
v_p_401_ = lean_string_utf8_next_fast(v_s_393_, v_p_u2080_394_);
lean_dec(v_p_u2080_394_);
v___x_402_ = 95;
v___x_403_ = lean_uint32_dec_eq(v_ch_400_, v___x_402_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_456_; 
v___x_404_ = lean_unsigned_to_nat(2u);
v___x_405_ = lean_nat_mod(v_ucount_397_, v___x_404_);
v___x_406_ = lean_unsigned_to_nat(0u);
v___x_456_ = lean_nat_dec_eq(v___x_405_, v___x_406_);
lean_dec(v___x_405_);
if (v___x_456_ == 0)
{
uint32_t v___x_457_; uint8_t v___x_458_; 
v___x_457_ = 48;
v___x_458_ = lean_uint32_dec_le(v___x_457_, v_ch_400_);
if (v___x_458_ == 0)
{
goto v___jp_443_;
}
else
{
uint32_t v___x_459_; uint8_t v___x_460_; 
v___x_459_ = 57;
v___x_460_ = lean_uint32_dec_le(v_ch_400_, v___x_459_);
if (v___x_460_ == 0)
{
goto v___jp_443_;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v_res_464_; uint8_t v___x_469_; 
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = lean_nat_shiftr(v_ucount_397_, v___x_461_);
lean_dec(v_ucount_397_);
v___x_463_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_462_, v_acc_396_);
v_res_464_ = l_Lean_Name_str___override(v_res_395_, v___x_463_);
v___x_469_ = lean_uint32_dec_eq(v_ch_400_, v___x_457_);
if (v___x_469_ == 0)
{
goto v___jp_465_;
}
else
{
uint8_t v_decide_470_; 
v_decide_470_ = lean_nat_dec_eq(v_p_401_, v___x_398_);
if (v_decide_470_ == 0)
{
uint32_t v___x_471_; uint8_t v___x_472_; 
v___x_471_ = lean_string_utf8_get_fast(v_s_393_, v_p_401_);
v___x_472_ = lean_uint32_dec_eq(v___x_471_, v___x_457_);
if (v___x_472_ == 0)
{
goto v___jp_465_;
}
else
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_string_utf8_next_fast(v_s_393_, v_p_401_);
v___x_474_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v_p_u2080_394_ = v___x_473_;
v_res_395_ = v_res_464_;
v_acc_396_ = v___x_474_;
v_ucount_397_ = v___x_406_;
goto _start;
}
}
else
{
goto v___jp_465_;
}
}
v___jp_465_:
{
uint32_t v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_466_ = lean_uint32_sub(v_ch_400_, v___x_457_);
v___x_467_ = lean_uint32_to_nat(v___x_466_);
v___x_468_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(v_s_393_, v_p_401_, v_res_464_, v___x_467_);
return v___x_468_;
}
}
}
}
else
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_nat_shiftr(v_ucount_397_, v___x_476_);
lean_dec(v_ucount_397_);
v___x_478_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_477_, v_acc_396_);
v___x_479_ = lean_string_push(v___x_478_, v_ch_400_);
v_p_u2080_394_ = v_p_401_;
v_acc_396_ = v___x_479_;
v_ucount_397_ = v___x_406_;
goto _start;
}
v___jp_407_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_408_ = l_Lean_Name_str___override(v_res_395_, v_acc_396_);
v___x_409_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_410_ = lean_unsigned_to_nat(1u);
v___x_411_ = lean_nat_shiftr(v_ucount_397_, v___x_410_);
lean_dec(v_ucount_397_);
v___x_412_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_411_, v___x_409_);
v___x_413_ = lean_string_push(v___x_412_, v_ch_400_);
v_p_u2080_394_ = v_p_401_;
v_res_395_ = v___x_408_;
v_acc_396_ = v___x_413_;
v_ucount_397_ = v___x_406_;
goto _start;
}
v___jp_415_:
{
uint32_t v___x_416_; uint8_t v___x_417_; 
v___x_416_ = 85;
v___x_417_ = lean_uint32_dec_eq(v_ch_400_, v___x_416_);
if (v___x_417_ == 0)
{
goto v___jp_407_;
}
else
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = lean_unsigned_to_nat(8u);
v___x_419_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v___x_418_, v_s_393_, v_p_401_, v___x_406_);
if (lean_obj_tag(v___x_419_) == 0)
{
goto v___jp_407_;
}
else
{
lean_object* v_val_420_; lean_object* v_fst_421_; lean_object* v_snd_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v_acc_425_; uint32_t v___x_426_; lean_object* v___x_427_; 
v_val_420_ = lean_ctor_get(v___x_419_, 0);
lean_inc(v_val_420_);
lean_dec_ref_known(v___x_419_, 1);
v_fst_421_ = lean_ctor_get(v_val_420_, 0);
lean_inc(v_fst_421_);
v_snd_422_ = lean_ctor_get(v_val_420_, 1);
lean_inc(v_snd_422_);
lean_dec(v_val_420_);
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = lean_nat_shiftr(v_ucount_397_, v___x_423_);
lean_dec(v_ucount_397_);
v_acc_425_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_424_, v_acc_396_);
v___x_426_ = l_Char_ofNat(v_snd_422_);
lean_dec(v_snd_422_);
v___x_427_ = lean_string_push(v_acc_425_, v___x_426_);
v_p_u2080_394_ = v_fst_421_;
v_acc_396_ = v___x_427_;
v_ucount_397_ = v___x_406_;
goto _start;
}
}
}
v___jp_429_:
{
uint32_t v___x_430_; uint8_t v___x_431_; 
v___x_430_ = 117;
v___x_431_ = lean_uint32_dec_eq(v_ch_400_, v___x_430_);
if (v___x_431_ == 0)
{
goto v___jp_415_;
}
else
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_unsigned_to_nat(4u);
v___x_433_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v___x_432_, v_s_393_, v_p_401_, v___x_406_);
if (lean_obj_tag(v___x_433_) == 0)
{
goto v___jp_415_;
}
else
{
lean_object* v_val_434_; lean_object* v_fst_435_; lean_object* v_snd_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v_acc_439_; uint32_t v___x_440_; lean_object* v___x_441_; 
v_val_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_val_434_);
lean_dec_ref_known(v___x_433_, 1);
v_fst_435_ = lean_ctor_get(v_val_434_, 0);
lean_inc(v_fst_435_);
v_snd_436_ = lean_ctor_get(v_val_434_, 1);
lean_inc(v_snd_436_);
lean_dec(v_val_434_);
v___x_437_ = lean_unsigned_to_nat(1u);
v___x_438_ = lean_nat_shiftr(v_ucount_397_, v___x_437_);
lean_dec(v_ucount_397_);
v_acc_439_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_438_, v_acc_396_);
v___x_440_ = l_Char_ofNat(v_snd_436_);
lean_dec(v_snd_436_);
v___x_441_ = lean_string_push(v_acc_439_, v___x_440_);
v_p_u2080_394_ = v_fst_435_;
v_acc_396_ = v___x_441_;
v_ucount_397_ = v___x_406_;
goto _start;
}
}
}
v___jp_443_:
{
uint32_t v___x_444_; uint8_t v___x_445_; 
v___x_444_ = 120;
v___x_445_ = lean_uint32_dec_eq(v_ch_400_, v___x_444_);
if (v___x_445_ == 0)
{
goto v___jp_429_;
}
else
{
lean_object* v___x_446_; 
v___x_446_ = l___private_Lean_Compiler_NameMangling_0__Lean_parseLowerHex_x3f(v___x_404_, v_s_393_, v_p_401_, v___x_406_);
if (lean_obj_tag(v___x_446_) == 0)
{
goto v___jp_429_;
}
else
{
lean_object* v_val_447_; lean_object* v_fst_448_; lean_object* v_snd_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v_acc_452_; uint32_t v___x_453_; lean_object* v___x_454_; 
v_val_447_ = lean_ctor_get(v___x_446_, 0);
lean_inc(v_val_447_);
lean_dec_ref_known(v___x_446_, 1);
v_fst_448_ = lean_ctor_get(v_val_447_, 0);
lean_inc(v_fst_448_);
v_snd_449_ = lean_ctor_get(v_val_447_, 1);
lean_inc(v_snd_449_);
lean_dec(v_val_447_);
v___x_450_ = lean_unsigned_to_nat(1u);
v___x_451_ = lean_nat_shiftr(v_ucount_397_, v___x_450_);
lean_dec(v_ucount_397_);
v_acc_452_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_451_, v_acc_396_);
v___x_453_ = l_Char_ofNat(v_snd_449_);
lean_dec(v_snd_449_);
v___x_454_ = lean_string_push(v_acc_452_, v___x_453_);
v_p_u2080_394_ = v_fst_448_;
v_acc_396_ = v___x_454_;
v_ucount_397_ = v___x_406_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = lean_unsigned_to_nat(1u);
v___x_482_ = lean_nat_add(v_ucount_397_, v___x_481_);
lean_dec(v_ucount_397_);
v_p_u2080_394_ = v_p_401_;
v_ucount_397_ = v___x_482_;
goto _start;
}
}
else
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
lean_dec(v_p_u2080_394_);
v___x_484_ = lean_unsigned_to_nat(1u);
v___x_485_ = lean_nat_shiftr(v_ucount_397_, v___x_484_);
lean_dec(v_ucount_397_);
v___x_486_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00__private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_spec__2(v___x_485_, v_acc_396_);
v___x_487_ = l_Lean_Name_str___override(v_res_395_, v___x_486_);
return v___x_487_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(lean_object* v_s_488_, lean_object* v_p_489_, lean_object* v_res_490_){
_start:
{
lean_object* v___x_491_; uint8_t v_decide_492_; 
v___x_491_ = lean_string_utf8_byte_size(v_s_488_);
v_decide_492_ = lean_nat_dec_eq(v_p_489_, v___x_491_);
if (v_decide_492_ == 0)
{
uint32_t v_ch_493_; lean_object* v_p_494_; uint32_t v___x_510_; uint8_t v___x_511_; 
v_ch_493_ = lean_string_utf8_get_fast(v_s_488_, v_p_489_);
v_p_494_ = lean_string_utf8_next_fast(v_s_488_, v_p_489_);
v___x_510_ = 48;
v___x_511_ = lean_uint32_dec_le(v___x_510_, v_ch_493_);
if (v___x_511_ == 0)
{
goto v___jp_500_;
}
else
{
uint32_t v___x_512_; uint8_t v___x_513_; 
v___x_512_ = 57;
v___x_513_ = lean_uint32_dec_le(v_ch_493_, v___x_512_);
if (v___x_513_ == 0)
{
goto v___jp_500_;
}
else
{
uint8_t v___x_514_; 
v___x_514_ = lean_uint32_dec_eq(v_ch_493_, v___x_510_);
if (v___x_514_ == 0)
{
goto v___jp_495_;
}
else
{
uint8_t v_decide_515_; 
v_decide_515_ = lean_nat_dec_eq(v_p_494_, v___x_491_);
if (v_decide_515_ == 0)
{
uint32_t v___x_516_; uint8_t v___x_517_; 
v___x_516_ = lean_string_utf8_get_fast(v_s_488_, v_p_494_);
v___x_517_ = lean_uint32_dec_eq(v___x_516_, v___x_510_);
if (v___x_517_ == 0)
{
goto v___jp_495_;
}
else
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_518_ = lean_string_utf8_next_fast(v_s_488_, v_p_494_);
v___x_519_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_520_ = lean_unsigned_to_nat(0u);
v___x_521_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_488_, v___x_518_, v_res_490_, v___x_519_, v___x_520_);
return v___x_521_;
}
}
else
{
goto v___jp_495_;
}
}
}
}
v___jp_495_:
{
uint32_t v___x_496_; uint32_t v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_496_ = 48;
v___x_497_ = lean_uint32_sub(v_ch_493_, v___x_496_);
v___x_498_ = lean_uint32_to_nat(v___x_497_);
v___x_499_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(v_s_488_, v_p_494_, v_res_490_, v___x_498_);
return v___x_499_;
}
v___jp_500_:
{
uint32_t v___x_501_; uint8_t v___x_502_; 
v___x_501_ = 95;
v___x_502_ = lean_uint32_dec_eq(v_ch_493_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_503_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_504_ = lean_string_push(v___x_503_, v_ch_493_);
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_488_, v_p_494_, v_res_490_, v___x_504_, v___x_505_);
return v___x_506_;
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((lean_object*)(l_String_Internal_mangle___closed__0));
v___x_508_ = lean_unsigned_to_nat(1u);
v___x_509_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_488_, v_p_494_, v_res_490_, v___x_507_, v___x_508_);
return v___x_509_;
}
}
}
else
{
return v_res_490_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(lean_object* v_s_522_, lean_object* v_p_523_, lean_object* v_res_524_, lean_object* v_n_525_){
_start:
{
lean_object* v___x_526_; uint8_t v_decide_527_; 
v___x_526_ = lean_string_utf8_byte_size(v_s_522_);
v_decide_527_ = lean_nat_dec_eq(v_p_523_, v___x_526_);
if (v_decide_527_ == 0)
{
uint32_t v_ch_528_; lean_object* v_p_529_; uint32_t v___x_535_; uint8_t v___x_536_; 
v_ch_528_ = lean_string_utf8_get_fast(v_s_522_, v_p_523_);
v_p_529_ = lean_string_utf8_next_fast(v_s_522_, v_p_523_);
lean_dec(v_p_523_);
v___x_535_ = 48;
v___x_536_ = lean_uint32_dec_le(v___x_535_, v_ch_528_);
if (v___x_536_ == 0)
{
goto v___jp_530_;
}
else
{
uint32_t v___x_537_; uint8_t v___x_538_; 
v___x_537_ = 57;
v___x_538_ = lean_uint32_dec_le(v_ch_528_, v___x_537_);
if (v___x_538_ == 0)
{
goto v___jp_530_;
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; uint32_t v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_539_ = lean_unsigned_to_nat(10u);
v___x_540_ = lean_nat_mul(v_n_525_, v___x_539_);
lean_dec(v_n_525_);
v___x_541_ = lean_uint32_sub(v_ch_528_, v___x_535_);
v___x_542_ = lean_uint32_to_nat(v___x_541_);
v___x_543_ = lean_nat_add(v___x_540_, v___x_542_);
lean_dec(v___x_542_);
lean_dec(v___x_540_);
v_p_523_ = v_p_529_;
v_n_525_ = v___x_543_;
goto _start;
}
}
v___jp_530_:
{
lean_object* v_res_531_; uint8_t v_decide_532_; 
v_res_531_ = l_Lean_Name_num___override(v_res_524_, v_n_525_);
v_decide_532_ = lean_nat_dec_eq(v_p_529_, v___x_526_);
if (v_decide_532_ == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = lean_string_utf8_next_fast(v_s_522_, v_p_529_);
v___x_534_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(v_s_522_, v___x_533_, v_res_531_);
return v___x_534_;
}
else
{
return v_res_531_;
}
}
}
else
{
lean_object* v___x_545_; 
lean_dec(v_p_523_);
v___x_545_ = l_Lean_Name_num___override(v_res_524_, v_n_525_);
return v___x_545_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum___boxed(lean_object* v_s_546_, lean_object* v_p_547_, lean_object* v_res_548_, lean_object* v_n_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_decodeNum(v_s_546_, v_p_547_, v_res_548_, v_n_549_);
lean_dec_ref(v_s_546_);
return v_res_550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart___boxed(lean_object* v_s_551_, lean_object* v_p_552_, lean_object* v_res_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(v_s_551_, v_p_552_, v_res_553_);
lean_dec(v_p_552_);
lean_dec_ref(v_s_551_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux___boxed(lean_object* v_s_555_, lean_object* v_p_u2080_556_, lean_object* v_res_557_, lean_object* v_acc_558_, lean_object* v_ucount_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux(v_s_555_, v_p_u2080_556_, v_res_557_, v_acc_558_, v_ucount_559_);
lean_dec_ref(v_s_555_);
return v_res_560_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_561_; lean_object* v___x_562_; 
v___x_561_ = 120;
v___x_562_ = lean_box_uint32(v___x_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg(uint32_t v_ch_563_, lean_object* v_x_564_, lean_object* v_h__1_565_, lean_object* v_h__2_566_){
_start:
{
uint32_t v___x_567_; uint8_t v___x_568_; 
v___x_567_ = 120;
v___x_568_ = lean_uint32_dec_eq(v_ch_563_, v___x_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; 
lean_dec(v_h__1_565_);
v___x_569_ = lean_box_uint32(v_ch_563_);
v___x_570_ = lean_apply_4(v_h__2_566_, v___x_569_, v_x_564_, lean_box(0), lean_box(0));
return v___x_570_;
}
else
{
if (lean_obj_tag(v_x_564_) == 0)
{
lean_object* v___x_571_; lean_object* v___x_572_; 
lean_dec(v_h__1_565_);
v___x_571_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1;
v___x_572_ = lean_apply_4(v_h__2_566_, v___x_571_, v_x_564_, lean_box(0), lean_box(0));
return v___x_572_;
}
else
{
lean_object* v_val_573_; lean_object* v_fst_574_; lean_object* v_snd_575_; lean_object* v___x_576_; 
lean_dec(v_h__2_566_);
v_val_573_ = lean_ctor_get(v_x_564_, 0);
lean_inc(v_val_573_);
lean_dec_ref_known(v_x_564_, 1);
v_fst_574_ = lean_ctor_get(v_val_573_, 0);
lean_inc(v_fst_574_);
v_snd_575_ = lean_ctor_get(v_val_573_, 1);
lean_inc(v_snd_575_);
lean_dec(v_val_573_);
v___x_576_ = lean_apply_3(v_h__1_565_, v_fst_574_, v_snd_575_, lean_box(0));
return v___x_576_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed(lean_object* v_ch_577_, lean_object* v_x_578_, lean_object* v_h__1_579_, lean_object* v_h__2_580_){
_start:
{
uint32_t v_ch_89__boxed_581_; lean_object* v_res_582_; 
v_ch_89__boxed_581_ = lean_unbox_uint32(v_ch_577_);
lean_dec(v_ch_577_);
v_res_582_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg(v_ch_89__boxed_581_, v_x_578_, v_h__1_579_, v_h__2_580_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter(lean_object* v_s_583_, lean_object* v_motive_584_, uint32_t v_ch_585_, lean_object* v_x_586_, lean_object* v_h__1_587_, lean_object* v_h__2_588_){
_start:
{
uint32_t v___x_589_; uint8_t v___x_590_; 
v___x_589_ = 120;
v___x_590_ = lean_uint32_dec_eq(v_ch_585_, v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
lean_dec(v_h__1_587_);
v___x_591_ = lean_box_uint32(v_ch_585_);
v___x_592_ = lean_apply_4(v_h__2_588_, v___x_591_, v_x_586_, lean_box(0), lean_box(0));
return v___x_592_;
}
else
{
if (lean_obj_tag(v_x_586_) == 0)
{
lean_object* v___x_593_; lean_object* v___x_594_; 
lean_dec(v_h__1_587_);
v___x_593_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1;
v___x_594_ = lean_apply_4(v_h__2_588_, v___x_593_, v_x_586_, lean_box(0), lean_box(0));
return v___x_594_;
}
else
{
lean_object* v_val_595_; lean_object* v_fst_596_; lean_object* v_snd_597_; lean_object* v___x_598_; 
lean_dec(v_h__2_588_);
v_val_595_ = lean_ctor_get(v_x_586_, 0);
lean_inc(v_val_595_);
lean_dec_ref_known(v_x_586_, 1);
v_fst_596_ = lean_ctor_get(v_val_595_, 0);
lean_inc(v_fst_596_);
v_snd_597_ = lean_ctor_get(v_val_595_, 1);
lean_inc(v_snd_597_);
lean_dec(v_val_595_);
v___x_598_ = lean_apply_3(v_h__1_587_, v_fst_596_, v_snd_597_, lean_box(0));
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___boxed(lean_object* v_s_599_, lean_object* v_motive_600_, lean_object* v_ch_601_, lean_object* v_x_602_, lean_object* v_h__1_603_, lean_object* v_h__2_604_){
_start:
{
uint32_t v_ch_119__boxed_605_; lean_object* v_res_606_; 
v_ch_119__boxed_605_ = lean_unbox_uint32(v_ch_601_);
lean_dec(v_ch_601_);
v_res_606_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter(v_s_599_, v_motive_600_, v_ch_119__boxed_605_, v_x_602_, v_h__1_603_, v_h__2_604_);
lean_dec_ref(v_s_599_);
return v_res_606_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_607_; lean_object* v___x_608_; 
v___x_607_ = 117;
v___x_608_ = lean_box_uint32(v___x_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg(uint32_t v_ch_609_, lean_object* v_x_610_, lean_object* v_h__1_611_, lean_object* v_h__2_612_){
_start:
{
uint32_t v___x_613_; uint8_t v___x_614_; 
v___x_613_ = 117;
v___x_614_ = lean_uint32_dec_eq(v_ch_609_, v___x_613_);
if (v___x_614_ == 0)
{
lean_object* v___x_615_; lean_object* v___x_616_; 
lean_dec(v_h__1_611_);
v___x_615_ = lean_box_uint32(v_ch_609_);
v___x_616_ = lean_apply_4(v_h__2_612_, v___x_615_, v_x_610_, lean_box(0), lean_box(0));
return v___x_616_;
}
else
{
if (lean_obj_tag(v_x_610_) == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; 
lean_dec(v_h__1_611_);
v___x_617_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1;
v___x_618_ = lean_apply_4(v_h__2_612_, v___x_617_, v_x_610_, lean_box(0), lean_box(0));
return v___x_618_;
}
else
{
lean_object* v_val_619_; lean_object* v_fst_620_; lean_object* v_snd_621_; lean_object* v___x_622_; 
lean_dec(v_h__2_612_);
v_val_619_ = lean_ctor_get(v_x_610_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v_x_610_, 1);
v_fst_620_ = lean_ctor_get(v_val_619_, 0);
lean_inc(v_fst_620_);
v_snd_621_ = lean_ctor_get(v_val_619_, 1);
lean_inc(v_snd_621_);
lean_dec(v_val_619_);
v___x_622_ = lean_apply_3(v_h__1_611_, v_fst_620_, v_snd_621_, lean_box(0));
return v___x_622_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed(lean_object* v_ch_623_, lean_object* v_x_624_, lean_object* v_h__1_625_, lean_object* v_h__2_626_){
_start:
{
uint32_t v_ch_89__boxed_627_; lean_object* v_res_628_; 
v_ch_89__boxed_627_ = lean_unbox_uint32(v_ch_623_);
lean_dec(v_ch_623_);
v_res_628_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg(v_ch_89__boxed_627_, v_x_624_, v_h__1_625_, v_h__2_626_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter(lean_object* v_s_629_, lean_object* v_motive_630_, uint32_t v_ch_631_, lean_object* v_x_632_, lean_object* v_h__1_633_, lean_object* v_h__2_634_){
_start:
{
uint32_t v___x_635_; uint8_t v___x_636_; 
v___x_635_ = 117;
v___x_636_ = lean_uint32_dec_eq(v_ch_631_, v___x_635_);
if (v___x_636_ == 0)
{
lean_object* v___x_637_; lean_object* v___x_638_; 
lean_dec(v_h__1_633_);
v___x_637_ = lean_box_uint32(v_ch_631_);
v___x_638_ = lean_apply_4(v_h__2_634_, v___x_637_, v_x_632_, lean_box(0), lean_box(0));
return v___x_638_;
}
else
{
if (lean_obj_tag(v_x_632_) == 0)
{
lean_object* v___x_639_; lean_object* v___x_640_; 
lean_dec(v_h__1_633_);
v___x_639_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1;
v___x_640_ = lean_apply_4(v_h__2_634_, v___x_639_, v_x_632_, lean_box(0), lean_box(0));
return v___x_640_;
}
else
{
lean_object* v_val_641_; lean_object* v_fst_642_; lean_object* v_snd_643_; lean_object* v___x_644_; 
lean_dec(v_h__2_634_);
v_val_641_ = lean_ctor_get(v_x_632_, 0);
lean_inc(v_val_641_);
lean_dec_ref_known(v_x_632_, 1);
v_fst_642_ = lean_ctor_get(v_val_641_, 0);
lean_inc(v_fst_642_);
v_snd_643_ = lean_ctor_get(v_val_641_, 1);
lean_inc(v_snd_643_);
lean_dec(v_val_641_);
v___x_644_ = lean_apply_3(v_h__1_633_, v_fst_642_, v_snd_643_, lean_box(0));
return v___x_644_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___boxed(lean_object* v_s_645_, lean_object* v_motive_646_, lean_object* v_ch_647_, lean_object* v_x_648_, lean_object* v_h__1_649_, lean_object* v_h__2_650_){
_start:
{
uint32_t v_ch_119__boxed_651_; lean_object* v_res_652_; 
v_ch_119__boxed_651_ = lean_unbox_uint32(v_ch_647_);
lean_dec(v_ch_647_);
v_res_652_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter(v_s_645_, v_motive_646_, v_ch_119__boxed_651_, v_x_648_, v_h__1_649_, v_h__2_650_);
lean_dec_ref(v_s_645_);
return v_res_652_;
}
}
static lean_object* _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1(void){
_start:
{
uint32_t v___x_653_; lean_object* v___x_654_; 
v___x_653_ = 85;
v___x_654_ = lean_box_uint32(v___x_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg(uint32_t v_ch_655_, lean_object* v_x_656_, lean_object* v_h__1_657_, lean_object* v_h__2_658_){
_start:
{
uint32_t v___x_659_; uint8_t v___x_660_; 
v___x_659_ = 85;
v___x_660_ = lean_uint32_dec_eq(v_ch_655_, v___x_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; 
lean_dec(v_h__1_657_);
v___x_661_ = lean_box_uint32(v_ch_655_);
v___x_662_ = lean_apply_4(v_h__2_658_, v___x_661_, v_x_656_, lean_box(0), lean_box(0));
return v___x_662_;
}
else
{
if (lean_obj_tag(v_x_656_) == 0)
{
lean_object* v___x_663_; lean_object* v___x_664_; 
lean_dec(v_h__1_657_);
v___x_663_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1;
v___x_664_ = lean_apply_4(v_h__2_658_, v___x_663_, v_x_656_, lean_box(0), lean_box(0));
return v___x_664_;
}
else
{
lean_object* v_val_665_; lean_object* v_fst_666_; lean_object* v_snd_667_; lean_object* v___x_668_; 
lean_dec(v_h__2_658_);
v_val_665_ = lean_ctor_get(v_x_656_, 0);
lean_inc(v_val_665_);
lean_dec_ref_known(v_x_656_, 1);
v_fst_666_ = lean_ctor_get(v_val_665_, 0);
lean_inc(v_fst_666_);
v_snd_667_ = lean_ctor_get(v_val_665_, 1);
lean_inc(v_snd_667_);
lean_dec(v_val_665_);
v___x_668_ = lean_apply_3(v_h__1_657_, v_fst_666_, v_snd_667_, lean_box(0));
return v___x_668_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed(lean_object* v_ch_669_, lean_object* v_x_670_, lean_object* v_h__1_671_, lean_object* v_h__2_672_){
_start:
{
uint32_t v_ch_89__boxed_673_; lean_object* v_res_674_; 
v_ch_89__boxed_673_ = lean_unbox_uint32(v_ch_669_);
lean_dec(v_ch_669_);
v_res_674_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg(v_ch_89__boxed_673_, v_x_670_, v_h__1_671_, v_h__2_672_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter(lean_object* v_s_675_, lean_object* v_motive_676_, uint32_t v_ch_677_, lean_object* v_x_678_, lean_object* v_h__1_679_, lean_object* v_h__2_680_){
_start:
{
uint32_t v___x_681_; uint8_t v___x_682_; 
v___x_681_ = 85;
v___x_682_ = lean_uint32_dec_eq(v_ch_677_, v___x_681_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; lean_object* v___x_684_; 
lean_dec(v_h__1_679_);
v___x_683_ = lean_box_uint32(v_ch_677_);
v___x_684_ = lean_apply_4(v_h__2_680_, v___x_683_, v_x_678_, lean_box(0), lean_box(0));
return v___x_684_;
}
else
{
if (lean_obj_tag(v_x_678_) == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; 
lean_dec(v_h__1_679_);
v___x_685_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___redArg___boxed__const__1;
v___x_686_ = lean_apply_4(v_h__2_680_, v___x_685_, v_x_678_, lean_box(0), lean_box(0));
return v___x_686_;
}
else
{
lean_object* v_val_687_; lean_object* v_fst_688_; lean_object* v_snd_689_; lean_object* v___x_690_; 
lean_dec(v_h__2_680_);
v_val_687_ = lean_ctor_get(v_x_678_, 0);
lean_inc(v_val_687_);
lean_dec_ref_known(v_x_678_, 1);
v_fst_688_ = lean_ctor_get(v_val_687_, 0);
lean_inc(v_fst_688_);
v_snd_689_ = lean_ctor_get(v_val_687_, 1);
lean_inc(v_snd_689_);
lean_dec(v_val_687_);
v___x_690_ = lean_apply_3(v_h__1_679_, v_fst_688_, v_snd_689_, lean_box(0));
return v___x_690_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter___boxed(lean_object* v_s_691_, lean_object* v_motive_692_, lean_object* v_ch_693_, lean_object* v_x_694_, lean_object* v_h__1_695_, lean_object* v_h__2_696_){
_start:
{
uint32_t v_ch_119__boxed_697_; lean_object* v_res_698_; 
v_ch_119__boxed_697_ = lean_unbox_uint32(v_ch_693_);
lean_dec(v_ch_693_);
v_res_698_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__1_splitter(v_s_691_, v_motive_692_, v_ch_119__boxed_697_, v_x_694_, v_h__1_695_, v_h__2_696_);
lean_dec_ref(v_s_691_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle(lean_object* v_s_699_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_700_ = lean_unsigned_to_nat(0u);
v___x_701_ = lean_box(0);
v___x_702_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_nameStart(v_s_699_, v___x_700_, v___x_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle___boxed(lean_object* v_s_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Lean_Name_demangle(v_s_703_);
lean_dec_ref(v_s_703_);
return v_res_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle_x3f(lean_object* v_s_705_){
_start:
{
lean_object* v_n_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v_n_706_ = l_Lean_Name_demangle(v_s_705_);
v___x_707_ = l___private_Lean_Compiler_NameMangling_0__Lean_Name_mangleAux(v_n_706_);
v___x_708_ = lean_string_dec_eq(v___x_707_, v_s_705_);
lean_dec_ref(v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; 
lean_dec(v_n_706_);
v___x_709_ = lean_box(0);
return v___x_709_;
}
else
{
lean_object* v___x_710_; 
v___x_710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_710_, 0, v_n_706_);
return v___x_710_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_demangle_x3f___boxed(lean_object* v_s_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_Name_demangle_x3f(v_s_711_);
lean_dec_ref(v_s_711_);
return v_res_712_;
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
l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1 = _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1();
lean_mark_persistent(l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__5_splitter___redArg___boxed__const__1);
l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1 = _init_l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1();
lean_mark_persistent(l___private_Lean_Compiler_NameMangling_0__Lean_Name_demangleAux_match__3_splitter___redArg___boxed__const__1);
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
