// Lean compiler output
// Module: Init.Data.ToString.Extra
// Imports: public import Init.Data.String.Defs public import Init.Data.Int.Repr import Init.Data.Char.Basic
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
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint32_t l_Nat_digitChar(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t l_Char_ofNat(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_instToStringUInt8___lam__0___boxed(lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_ByteArray_toList(lean_object*);
lean_object* l_Lean_Syntax_mkLit(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_repr___boxed(lean_object*);
lean_object* lean_array_to_list(lean_object*);
static const lean_string_object l_List_toString___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_toString___redArg___lam__0___closed__0 = (const lean_object*)&l_List_toString___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_toString___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_toString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___redArg___closed__0 = (const lean_object*)&l_List_toString___redArg___closed__0_value;
static const lean_string_object l_List_toString___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___redArg___closed__1 = (const lean_object*)&l_List_toString___redArg___closed__1_value;
static const lean_string_object l_List_toString___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___redArg___closed__2 = (const lean_object*)&l_List_toString___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_toString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instToStringList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instToStringList(lean_object*, lean_object*);
static const lean_string_object l_instToStringArray___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_instToStringArray___redArg___lam__0___closed__0 = (const lean_object*)&l_instToStringArray___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_instToStringArray___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instToStringArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instToStringArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instToStringByteArray___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instToStringByteArray___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instToStringByteArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringUInt8___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instToStringByteArray___closed__0 = (const lean_object*)&l_instToStringByteArray___closed__0_value;
static const lean_closure_object l_instToStringByteArray___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringByteArray___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_instToStringByteArray___closed__0_value)} };
static const lean_object* l_instToStringByteArray___closed__1 = (const lean_object*)&l_instToStringByteArray___closed__1_value;
LEAN_EXPORT const lean_object* l_instToStringByteArray = (const lean_object*)&l_instToStringByteArray___closed__1_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\x"};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__0 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__0_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__1 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__1_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\r"};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__2 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__2_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\t"};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__3 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__3_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\n"};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__4 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__4_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\\\"};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__5 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__5_value;
static const lean_string_object l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\\\""};
static const lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__6 = (const lean_object*)&l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__6_value;
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00ByteArray_quote_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00ByteArray_quote_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_ByteArray_quote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "b\""};
static const lean_object* l_ByteArray_quote___closed__0 = (const lean_object*)&l_ByteArray_quote___closed__0_value;
LEAN_EXPORT lean_object* l_ByteArray_quote(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_quote___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instReprByteArray___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instReprByteArray___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instReprByteArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instReprByteArray___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instReprByteArray___closed__0 = (const lean_object*)&l_instReprByteArray___closed__0_value;
LEAN_EXPORT const lean_object* l_instReprByteArray = (const lean_object*)&l_instReprByteArray___closed__0_value;
LEAN_EXPORT lean_object* l_instQuoteByteArrayByteStrLitKind___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instQuoteByteArrayByteStrLitKind___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_instQuoteByteArrayByteStrLitKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "byteStr"};
static const lean_object* l_instQuoteByteArrayByteStrLitKind___closed__0 = (const lean_object*)&l_instQuoteByteArrayByteStrLitKind___closed__0_value;
static const lean_ctor_object l_instQuoteByteArrayByteStrLitKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_instQuoteByteArrayByteStrLitKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(170, 72, 254, 84, 252, 92, 86, 27)}};
static const lean_object* l_instQuoteByteArrayByteStrLitKind___closed__1 = (const lean_object*)&l_instQuoteByteArrayByteStrLitKind___closed__1_value;
static const lean_closure_object l_instQuoteByteArrayByteStrLitKind___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instQuoteByteArrayByteStrLitKind___lam__0___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_instQuoteByteArrayByteStrLitKind___closed__1_value)} };
static const lean_object* l_instQuoteByteArrayByteStrLitKind___closed__2 = (const lean_object*)&l_instQuoteByteArrayByteStrLitKind___closed__2_value;
LEAN_EXPORT const lean_object* l_instQuoteByteArrayByteStrLitKind = (const lean_object*)&l_instQuoteByteArrayByteStrLitKind___closed__2_value;
static const lean_closure_object l_instToStringInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_repr___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instToStringInt___closed__0 = (const lean_object*)&l_instToStringInt___closed__0_value;
LEAN_EXPORT const lean_object* l_instToStringInt = (const lean_object*)&l_instToStringInt___closed__0_value;
LEAN_EXPORT lean_object* l_List_toString___redArg___lam__0(lean_object* v_inst_2_, lean_object* v_l_3_, lean_object* v_r_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_5_ = ((lean_object*)(l_List_toString___redArg___lam__0___closed__0));
v___x_6_ = lean_string_append(v_l_3_, v___x_5_);
v___x_7_ = lean_apply_1(v_inst_2_, v_r_4_);
v___x_8_ = lean_string_append(v___x_6_, v___x_7_);
lean_dec_ref(v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_List_toString___redArg(lean_object* v_inst_12_, lean_object* v_x_13_){
_start:
{
if (lean_obj_tag(v_x_13_) == 0)
{
lean_object* v___x_14_; 
lean_dec_ref(v_inst_12_);
v___x_14_ = ((lean_object*)(l_List_toString___redArg___closed__0));
return v___x_14_;
}
else
{
lean_object* v_tail_15_; 
v_tail_15_ = lean_ctor_get(v_x_13_, 1);
if (lean_obj_tag(v_tail_15_) == 0)
{
lean_object* v_head_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v_head_16_ = lean_ctor_get(v_x_13_, 0);
lean_inc(v_head_16_);
lean_dec_ref_known(v_x_13_, 2);
v___x_17_ = ((lean_object*)(l_List_toString___redArg___closed__1));
v___x_18_ = lean_apply_1(v_inst_12_, v_head_16_);
v___x_19_ = lean_string_append(v___x_17_, v___x_18_);
lean_dec_ref(v___x_18_);
v___x_20_ = ((lean_object*)(l_List_toString___redArg___closed__2));
v___x_21_ = lean_string_append(v___x_19_, v___x_20_);
return v___x_21_;
}
else
{
lean_object* v_head_22_; lean_object* v___f_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; uint32_t v___x_28_; lean_object* v___x_29_; 
lean_inc_ref(v_tail_15_);
v_head_22_ = lean_ctor_get(v_x_13_, 0);
lean_inc(v_head_22_);
lean_dec_ref_known(v_x_13_, 2);
lean_inc_ref(v_inst_12_);
v___f_23_ = lean_alloc_closure((void*)(l_List_toString___redArg___lam__0), 3, 1);
lean_closure_set(v___f_23_, 0, v_inst_12_);
v___x_24_ = ((lean_object*)(l_List_toString___redArg___closed__1));
v___x_25_ = lean_apply_1(v_inst_12_, v_head_22_);
v___x_26_ = lean_string_append(v___x_24_, v___x_25_);
lean_dec_ref(v___x_25_);
v___x_27_ = l_List_foldl___redArg(v___f_23_, v___x_26_, v_tail_15_);
v___x_28_ = 93;
v___x_29_ = lean_string_push(v___x_27_, v___x_28_);
return v___x_29_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_toString(lean_object* v_00_u03b1_30_, lean_object* v_inst_31_, lean_object* v_x_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_List_toString___redArg(v_inst_31_, v_x_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_instToStringList___redArg(lean_object* v_inst_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = lean_alloc_closure((void*)(l_List_toString), 3, 2);
lean_closure_set(v___x_35_, 0, lean_box(0));
lean_closure_set(v___x_35_, 1, v_inst_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_instToStringList(lean_object* v_00_u03b1_36_, lean_object* v_inst_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = lean_alloc_closure((void*)(l_List_toString), 3, 2);
lean_closure_set(v___x_38_, 0, lean_box(0));
lean_closure_set(v___x_38_, 1, v_inst_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_instToStringArray___redArg___lam__0(lean_object* v_inst_40_, lean_object* v_xs_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_42_ = ((lean_object*)(l_instToStringArray___redArg___lam__0___closed__0));
v___x_43_ = lean_array_to_list(v_xs_41_);
v___x_44_ = l_List_toString___redArg(v_inst_40_, v___x_43_);
v___x_45_ = lean_string_append(v___x_42_, v___x_44_);
lean_dec_ref(v___x_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_instToStringArray___redArg(lean_object* v_inst_46_){
_start:
{
lean_object* v___f_47_; 
v___f_47_ = lean_alloc_closure((void*)(l_instToStringArray___redArg___lam__0), 2, 1);
lean_closure_set(v___f_47_, 0, v_inst_46_);
return v___f_47_;
}
}
LEAN_EXPORT lean_object* l_instToStringArray(lean_object* v_00_u03b1_48_, lean_object* v_inst_49_){
_start:
{
lean_object* v___f_50_; 
v___f_50_ = lean_alloc_closure((void*)(l_instToStringArray___redArg___lam__0), 2, 1);
lean_closure_set(v___f_50_, 0, v_inst_49_);
return v___f_50_;
}
}
LEAN_EXPORT lean_object* l_instToStringByteArray___lam__0(lean_object* v___f_51_, lean_object* v_bs_52_){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = l_ByteArray_toList(v_bs_52_);
v___x_54_ = l_List_toString___redArg(v___f_51_, v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_instToStringByteArray___lam__0___boxed(lean_object* v___f_55_, lean_object* v_bs_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l_instToStringByteArray___lam__0(v___f_55_, v_bs_56_);
lean_dec_ref(v_bs_56_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc(lean_object* v_b_69_){
_start:
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = lean_unsigned_to_nat(34u);
v___x_81_ = lean_nat_dec_eq(v_b_69_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_82_ = lean_unsigned_to_nat(92u);
v___x_83_ = lean_nat_dec_eq(v_b_69_, v___x_82_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_84_ = lean_unsigned_to_nat(10u);
v___x_85_ = lean_nat_dec_eq(v_b_69_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = lean_unsigned_to_nat(9u);
v___x_87_ = lean_nat_dec_eq(v_b_69_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; uint8_t v___x_89_; 
v___x_88_ = lean_unsigned_to_nat(13u);
v___x_89_ = lean_nat_dec_eq(v_b_69_, v___x_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(32u);
v___x_91_ = lean_nat_dec_le(v___x_90_, v_b_69_);
if (v___x_91_ == 0)
{
goto v___jp_70_;
}
else
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = lean_unsigned_to_nat(126u);
v___x_93_ = lean_nat_dec_le(v_b_69_, v___x_92_);
if (v___x_93_ == 0)
{
goto v___jp_70_;
}
else
{
uint32_t v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = l_Char_ofNat(v_b_69_);
v___x_95_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__1));
v___x_96_ = lean_string_push(v___x_95_, v___x_94_);
return v___x_96_;
}
}
}
else
{
lean_object* v___x_97_; 
v___x_97_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__2));
return v___x_97_;
}
}
else
{
lean_object* v___x_98_; 
v___x_98_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__3));
return v___x_98_;
}
}
else
{
lean_object* v___x_99_; 
v___x_99_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__4));
return v___x_99_;
}
}
else
{
lean_object* v___x_100_; 
v___x_100_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__5));
return v___x_100_;
}
}
else
{
lean_object* v___x_101_; 
v___x_101_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__6));
return v___x_101_;
}
v___jp_70_:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; uint32_t v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; uint32_t v___x_78_; lean_object* v___x_79_; 
v___x_71_ = ((lean_object*)(l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___closed__0));
v___x_72_ = lean_unsigned_to_nat(16u);
v___x_73_ = lean_unsigned_to_nat(4u);
v___x_74_ = lean_nat_shiftr(v_b_69_, v___x_73_);
v___x_75_ = l_Nat_digitChar(v___x_74_);
lean_dec(v___x_74_);
v___x_76_ = lean_string_push(v___x_71_, v___x_75_);
v___x_77_ = lean_nat_mod(v_b_69_, v___x_72_);
v___x_78_ = l_Nat_digitChar(v___x_77_);
lean_dec(v___x_77_);
v___x_79_ = lean_string_push(v___x_76_, v___x_78_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc___boxed(lean_object* v_b_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc(v_b_102_);
lean_dec(v_b_102_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00ByteArray_quote_spec__0(lean_object* v_as_104_, size_t v_i_105_, size_t v_stop_106_, lean_object* v_b_107_){
_start:
{
uint8_t v___x_108_; 
v___x_108_ = lean_usize_dec_eq(v_i_105_, v_stop_106_);
if (v___x_108_ == 0)
{
uint8_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; size_t v___x_113_; size_t v___x_114_; 
v___x_109_ = lean_byte_array_uget(v_as_104_, v_i_105_);
v___x_110_ = lean_uint8_to_nat(v___x_109_);
v___x_111_ = l___private_Init_Data_ToString_Extra_0__ByteArray_quote_esc(v___x_110_);
v___x_112_ = lean_string_append(v_b_107_, v___x_111_);
lean_dec_ref(v___x_111_);
v___x_113_ = ((size_t)1ULL);
v___x_114_ = lean_usize_add(v_i_105_, v___x_113_);
v_i_105_ = v___x_114_;
v_b_107_ = v___x_112_;
goto _start;
}
else
{
return v_b_107_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_foldlMUnsafe_fold___at___00ByteArray_quote_spec__0___boxed(lean_object* v_as_116_, lean_object* v_i_117_, lean_object* v_stop_118_, lean_object* v_b_119_){
_start:
{
size_t v_i_boxed_120_; size_t v_stop_boxed_121_; lean_object* v_res_122_; 
v_i_boxed_120_ = lean_unbox_usize(v_i_117_);
lean_dec(v_i_117_);
v_stop_boxed_121_ = lean_unbox_usize(v_stop_118_);
lean_dec(v_stop_118_);
v_res_122_ = l_ByteArray_foldlMUnsafe_fold___at___00ByteArray_quote_spec__0(v_as_116_, v_i_boxed_120_, v_stop_boxed_121_, v_b_119_);
lean_dec_ref(v_as_116_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_quote(lean_object* v_bs_124_){
_start:
{
lean_object* v___y_126_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_129_ = ((lean_object*)(l_ByteArray_quote___closed__0));
v___x_130_ = lean_unsigned_to_nat(0u);
v___x_131_ = lean_byte_array_size(v_bs_124_);
v___x_132_ = lean_nat_dec_lt(v___x_130_, v___x_131_);
if (v___x_132_ == 0)
{
v___y_126_ = v___x_129_;
goto v___jp_125_;
}
else
{
size_t v___x_133_; size_t v___x_134_; lean_object* v___x_135_; 
v___x_133_ = ((size_t)0ULL);
v___x_134_ = lean_usize_of_nat(v___x_131_);
v___x_135_ = l_ByteArray_foldlMUnsafe_fold___at___00ByteArray_quote_spec__0(v_bs_124_, v___x_133_, v___x_134_, v___x_129_);
v___y_126_ = v___x_135_;
goto v___jp_125_;
}
v___jp_125_:
{
uint32_t v___x_127_; lean_object* v___x_128_; 
v___x_127_ = 34;
v___x_128_ = lean_string_push(v___y_126_, v___x_127_);
return v___x_128_;
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_quote___boxed(lean_object* v_bs_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_ByteArray_quote(v_bs_136_);
lean_dec_ref(v_bs_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_instReprByteArray___lam__0(lean_object* v_bs_138_, lean_object* v_x_139_){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = l_ByteArray_quote(v_bs_138_);
v___x_141_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_instReprByteArray___lam__0___boxed(lean_object* v_bs_142_, lean_object* v_x_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_instReprByteArray___lam__0(v_bs_142_, v_x_143_);
lean_dec(v_x_143_);
lean_dec_ref(v_bs_142_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_instQuoteByteArrayByteStrLitKind___lam__0(lean_object* v___x_147_, lean_object* v_bs_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = l_ByteArray_quote(v_bs_148_);
v___x_150_ = lean_box(2);
v___x_151_ = l_Lean_Syntax_mkLit(v___x_147_, v___x_149_, v___x_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_instQuoteByteArrayByteStrLitKind___lam__0___boxed(lean_object* v___x_152_, lean_object* v_bs_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_instQuoteByteArrayByteStrLitKind___lam__0(v___x_152_, v_bs_153_);
lean_dec_ref(v_bs_153_);
return v_res_154_;
}
}
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_ToString_Extra(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_ToString_Extra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* initialize_Init_Data_Char_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_ToString_Extra(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_ToString_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_ToString_Extra(builtin);
}
#ifdef __cplusplus
}
#endif
