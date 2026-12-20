// Lean compiler output
// Module: Init.Data.Array.BinSearch
// Imports: public import Init.Data.Array.Basic import Init.Data.Bool import Init.Omega import Init.WFTactics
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
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Option_isSome___boxed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_binSearch___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Array_binSearch___redArg___closed__0 = (const lean_object*)&l_Array_binSearch___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_binSearch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Array_binSearchContains___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Option_isSome___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Array_binSearchContains___redArg___closed__0 = (const lean_object*)&l_Array_binSearchContains___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Array_binSearchContains___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchContains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_binSearchContains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchContains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsertM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Array_binInsert___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__0 = (const lean_object*)&l_Array_binInsert___redArg___closed__0_value;
static const lean_closure_object l_Array_binInsert___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__1 = (const lean_object*)&l_Array_binInsert___redArg___closed__1_value;
static const lean_closure_object l_Array_binInsert___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__2 = (const lean_object*)&l_Array_binInsert___redArg___closed__2_value;
static const lean_closure_object l_Array_binInsert___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__3 = (const lean_object*)&l_Array_binInsert___redArg___closed__3_value;
static const lean_closure_object l_Array_binInsert___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__4 = (const lean_object*)&l_Array_binInsert___redArg___closed__4_value;
static const lean_closure_object l_Array_binInsert___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__5 = (const lean_object*)&l_Array_binInsert___redArg___closed__5_value;
static const lean_closure_object l_Array_binInsert___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Array_binInsert___redArg___closed__6 = (const lean_object*)&l_Array_binInsert___redArg___closed__6_value;
static const lean_ctor_object l_Array_binInsert___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_binInsert___redArg___closed__0_value),((lean_object*)&l_Array_binInsert___redArg___closed__1_value)}};
static const lean_object* l_Array_binInsert___redArg___closed__7 = (const lean_object*)&l_Array_binInsert___redArg___closed__7_value;
static const lean_ctor_object l_Array_binInsert___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_binInsert___redArg___closed__7_value),((lean_object*)&l_Array_binInsert___redArg___closed__2_value),((lean_object*)&l_Array_binInsert___redArg___closed__3_value),((lean_object*)&l_Array_binInsert___redArg___closed__4_value),((lean_object*)&l_Array_binInsert___redArg___closed__5_value)}};
static const lean_object* l_Array_binInsert___redArg___closed__8 = (const lean_object*)&l_Array_binInsert___redArg___closed__8_value;
static const lean_ctor_object l_Array_binInsert___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_binInsert___redArg___closed__8_value),((lean_object*)&l_Array_binInsert___redArg___closed__6_value)}};
static const lean_object* l_Array_binInsert___redArg___closed__9 = (const lean_object*)&l_Array_binInsert___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Array_binInsert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binInsert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___redArg(lean_object* v_lt_1_, lean_object* v_found_2_, lean_object* v_as_3_, lean_object* v_k_4_, lean_object* v_x_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v_m_12_; lean_object* v_a_13_; lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_10_ = lean_nat_add(v_x_5_, v_x_6_);
v___x_11_ = lean_unsigned_to_nat(1u);
v_m_12_ = lean_nat_shiftr(v___x_10_, v___x_11_);
lean_dec(v___x_10_);
v_a_13_ = lean_array_fget_borrowed(v_as_3_, v_m_12_);
lean_inc_ref(v_lt_1_);
lean_inc(v_k_4_);
lean_inc(v_a_13_);
v___x_14_ = lean_apply_2(v_lt_1_, v_a_13_, v_k_4_);
v___x_15_ = lean_unbox(v___x_14_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; uint8_t v___x_17_; 
lean_dec(v_x_6_);
lean_inc_ref(v_lt_1_);
lean_inc(v_a_13_);
lean_inc(v_k_4_);
v___x_16_ = lean_apply_2(v_lt_1_, v_k_4_, v_a_13_);
v___x_17_ = lean_unbox(v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_dec(v_m_12_);
lean_dec(v_x_5_);
lean_dec(v_k_4_);
lean_dec_ref(v_lt_1_);
lean_inc(v_a_13_);
v___x_18_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_18_, 0, v_a_13_);
v___x_19_ = lean_apply_1(v_found_2_, v___x_18_);
return v___x_19_;
}
else
{
lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_20_ = lean_unsigned_to_nat(0u);
v___x_21_ = lean_nat_dec_eq(v_m_12_, v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_22_ = lean_nat_sub(v_m_12_, v___x_11_);
lean_dec(v_m_12_);
v___x_23_ = lean_nat_dec_lt(v___x_22_, v_x_5_);
if (v___x_23_ == 0)
{
v_x_6_ = v___x_22_;
goto _start;
}
else
{
lean_dec(v___x_22_);
lean_dec(v_x_5_);
lean_dec(v_k_4_);
lean_dec_ref(v_lt_1_);
goto v___jp_7_;
}
}
else
{
lean_dec(v_m_12_);
lean_dec(v_x_5_);
lean_dec(v_k_4_);
lean_dec_ref(v_lt_1_);
goto v___jp_7_;
}
}
}
else
{
lean_object* v___x_25_; uint8_t v___x_26_; 
lean_dec(v_x_5_);
v___x_25_ = lean_nat_add(v_m_12_, v___x_11_);
lean_dec(v_m_12_);
v___x_26_ = lean_nat_dec_le(v___x_25_, v_x_6_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; lean_object* v___x_28_; 
lean_dec(v___x_25_);
lean_dec(v_x_6_);
lean_dec(v_k_4_);
lean_dec_ref(v_lt_1_);
v___x_27_ = lean_box(0);
v___x_28_ = lean_apply_1(v_found_2_, v___x_27_);
return v___x_28_;
}
else
{
v_x_5_ = v___x_25_;
goto _start;
}
}
v___jp_7_:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = lean_box(0);
v___x_9_ = lean_apply_1(v_found_2_, v___x_8_);
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___redArg___boxed(lean_object* v_lt_30_, lean_object* v_found_31_, lean_object* v_as_32_, lean_object* v_k_33_, lean_object* v_x_34_, lean_object* v_x_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Array_binSearchAux___redArg(v_lt_30_, v_found_31_, v_as_32_, v_k_33_, v_x_34_, v_x_35_);
lean_dec_ref(v_as_32_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux(lean_object* v_00_u03b1_37_, lean_object* v_00_u03b2_38_, lean_object* v_lt_39_, lean_object* v_found_40_, lean_object* v_as_41_, lean_object* v_k_42_, lean_object* v_x_43_, lean_object* v_x_44_, lean_object* v_x_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Array_binSearchAux___redArg(v_lt_39_, v_found_40_, v_as_41_, v_k_42_, v_x_43_, v_x_44_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___boxed(lean_object* v_00_u03b1_47_, lean_object* v_00_u03b2_48_, lean_object* v_lt_49_, lean_object* v_found_50_, lean_object* v_as_51_, lean_object* v_k_52_, lean_object* v_x_53_, lean_object* v_x_54_, lean_object* v_x_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Array_binSearchAux(v_00_u03b1_47_, v_00_u03b2_48_, v_lt_49_, v_found_50_, v_as_51_, v_k_52_, v_x_53_, v_x_54_, v_x_55_);
lean_dec_ref(v_as_51_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearch___redArg(lean_object* v_as_58_, lean_object* v_k_59_, lean_object* v_lt_60_, lean_object* v_lo_61_, lean_object* v_hi_62_){
_start:
{
lean_object* v___y_64_; lean_object* v___x_69_; uint8_t v___x_70_; 
v___x_69_ = lean_array_get_size(v_as_58_);
v___x_70_ = lean_nat_dec_lt(v_lo_61_, v___x_69_);
if (v___x_70_ == 0)
{
lean_object* v___x_71_; 
lean_dec(v_hi_62_);
lean_dec(v_lo_61_);
lean_dec_ref(v_lt_60_);
lean_dec(v_k_59_);
v___x_71_ = lean_box(0);
return v___x_71_;
}
else
{
uint8_t v___x_72_; 
v___x_72_ = lean_nat_dec_lt(v_hi_62_, v___x_69_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v___x_74_; 
lean_dec(v_hi_62_);
v___x_73_ = lean_unsigned_to_nat(1u);
v___x_74_ = lean_nat_sub(v___x_69_, v___x_73_);
v___y_64_ = v___x_74_;
goto v___jp_63_;
}
else
{
v___y_64_ = v_hi_62_;
goto v___jp_63_;
}
}
v___jp_63_:
{
uint8_t v___x_65_; 
v___x_65_ = lean_nat_dec_le(v_lo_61_, v___y_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; 
lean_dec(v___y_64_);
lean_dec(v_lo_61_);
lean_dec_ref(v_lt_60_);
lean_dec(v_k_59_);
v___x_66_ = lean_box(0);
return v___x_66_;
}
else
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = ((lean_object*)(l_Array_binSearch___redArg___closed__0));
v___x_68_ = l_Array_binSearchAux___redArg(v_lt_60_, v___x_67_, v_as_58_, v_k_59_, v_lo_61_, v___y_64_);
return v___x_68_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearch___redArg___boxed(lean_object* v_as_75_, lean_object* v_k_76_, lean_object* v_lt_77_, lean_object* v_lo_78_, lean_object* v_hi_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l_Array_binSearch___redArg(v_as_75_, v_k_76_, v_lt_77_, v_lo_78_, v_hi_79_);
lean_dec_ref(v_as_75_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearch(lean_object* v_00_u03b1_81_, lean_object* v_as_82_, lean_object* v_k_83_, lean_object* v_lt_84_, lean_object* v_lo_85_, lean_object* v_hi_86_){
_start:
{
lean_object* v___y_88_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = lean_array_get_size(v_as_82_);
v___x_94_ = lean_nat_dec_lt(v_lo_85_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; 
lean_dec(v_hi_86_);
lean_dec(v_lo_85_);
lean_dec_ref(v_lt_84_);
lean_dec(v_k_83_);
v___x_95_ = lean_box(0);
return v___x_95_;
}
else
{
uint8_t v___x_96_; 
v___x_96_ = lean_nat_dec_lt(v_hi_86_, v___x_93_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; lean_object* v___x_98_; 
lean_dec(v_hi_86_);
v___x_97_ = lean_unsigned_to_nat(1u);
v___x_98_ = lean_nat_sub(v___x_93_, v___x_97_);
v___y_88_ = v___x_98_;
goto v___jp_87_;
}
else
{
v___y_88_ = v_hi_86_;
goto v___jp_87_;
}
}
v___jp_87_:
{
uint8_t v___x_89_; 
v___x_89_ = lean_nat_dec_le(v_lo_85_, v___y_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; 
lean_dec(v___y_88_);
lean_dec(v_lo_85_);
lean_dec_ref(v_lt_84_);
lean_dec(v_k_83_);
v___x_90_ = lean_box(0);
return v___x_90_;
}
else
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = ((lean_object*)(l_Array_binSearch___redArg___closed__0));
v___x_92_ = l_Array_binSearchAux___redArg(v_lt_84_, v___x_91_, v_as_82_, v_k_83_, v_lo_85_, v___y_88_);
return v___x_92_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearch___boxed(lean_object* v_00_u03b1_99_, lean_object* v_as_100_, lean_object* v_k_101_, lean_object* v_lt_102_, lean_object* v_lo_103_, lean_object* v_hi_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = l_Array_binSearch(v_00_u03b1_99_, v_as_100_, v_k_101_, v_lt_102_, v_lo_103_, v_hi_104_);
lean_dec_ref(v_as_100_);
return v_res_105_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchContains___redArg(lean_object* v_as_107_, lean_object* v_k_108_, lean_object* v_lt_109_, lean_object* v_lo_110_, lean_object* v_hi_111_){
_start:
{
lean_object* v___y_113_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = lean_array_get_size(v_as_107_);
v___x_119_ = lean_nat_dec_lt(v_lo_110_, v___x_118_);
if (v___x_119_ == 0)
{
lean_dec(v_hi_111_);
lean_dec(v_lo_110_);
lean_dec_ref(v_lt_109_);
lean_dec(v_k_108_);
return v___x_119_;
}
else
{
uint8_t v___x_120_; 
v___x_120_ = lean_nat_dec_lt(v_hi_111_, v___x_118_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; lean_object* v___x_122_; 
lean_dec(v_hi_111_);
v___x_121_ = lean_unsigned_to_nat(1u);
v___x_122_ = lean_nat_sub(v___x_118_, v___x_121_);
v___y_113_ = v___x_122_;
goto v___jp_112_;
}
else
{
v___y_113_ = v_hi_111_;
goto v___jp_112_;
}
}
v___jp_112_:
{
uint8_t v___x_114_; 
v___x_114_ = lean_nat_dec_le(v_lo_110_, v___y_113_);
if (v___x_114_ == 0)
{
lean_dec(v___y_113_);
lean_dec(v_lo_110_);
lean_dec_ref(v_lt_109_);
lean_dec(v_k_108_);
return v___x_114_;
}
else
{
lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_115_ = ((lean_object*)(l_Array_binSearchContains___redArg___closed__0));
v___x_116_ = l_Array_binSearchAux___redArg(v_lt_109_, v___x_115_, v_as_107_, v_k_108_, v_lo_110_, v___y_113_);
v___x_117_ = lean_unbox(v___x_116_);
lean_dec(v___x_116_);
return v___x_117_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchContains___redArg___boxed(lean_object* v_as_123_, lean_object* v_k_124_, lean_object* v_lt_125_, lean_object* v_lo_126_, lean_object* v_hi_127_){
_start:
{
uint8_t v_res_128_; lean_object* v_r_129_; 
v_res_128_ = l_Array_binSearchContains___redArg(v_as_123_, v_k_124_, v_lt_125_, v_lo_126_, v_hi_127_);
lean_dec_ref(v_as_123_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchContains(lean_object* v_00_u03b1_130_, lean_object* v_as_131_, lean_object* v_k_132_, lean_object* v_lt_133_, lean_object* v_lo_134_, lean_object* v_hi_135_){
_start:
{
lean_object* v___y_137_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = lean_array_get_size(v_as_131_);
v___x_143_ = lean_nat_dec_lt(v_lo_134_, v___x_142_);
if (v___x_143_ == 0)
{
lean_dec(v_hi_135_);
lean_dec(v_lo_134_);
lean_dec_ref(v_lt_133_);
lean_dec(v_k_132_);
return v___x_143_;
}
else
{
uint8_t v___x_144_; 
v___x_144_ = lean_nat_dec_lt(v_hi_135_, v___x_142_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; lean_object* v___x_146_; 
lean_dec(v_hi_135_);
v___x_145_ = lean_unsigned_to_nat(1u);
v___x_146_ = lean_nat_sub(v___x_142_, v___x_145_);
v___y_137_ = v___x_146_;
goto v___jp_136_;
}
else
{
v___y_137_ = v_hi_135_;
goto v___jp_136_;
}
}
v___jp_136_:
{
uint8_t v___x_138_; 
v___x_138_ = lean_nat_dec_le(v_lo_134_, v___y_137_);
if (v___x_138_ == 0)
{
lean_dec(v___y_137_);
lean_dec(v_lo_134_);
lean_dec_ref(v_lt_133_);
lean_dec(v_k_132_);
return v___x_138_;
}
else
{
lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v___x_141_; 
v___x_139_ = ((lean_object*)(l_Array_binSearchContains___redArg___closed__0));
v___x_140_ = l_Array_binSearchAux___redArg(v_lt_133_, v___x_139_, v_as_131_, v_k_132_, v_lo_134_, v___y_137_);
v___x_141_ = lean_unbox(v___x_140_);
lean_dec(v___x_140_);
return v___x_141_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchContains___boxed(lean_object* v_00_u03b1_147_, lean_object* v_as_148_, lean_object* v_k_149_, lean_object* v_lt_150_, lean_object* v_lo_151_, lean_object* v_hi_152_){
_start:
{
uint8_t v_res_153_; lean_object* v_r_154_; 
v_res_153_ = l_Array_binSearchContains(v_00_u03b1_147_, v_as_148_, v_k_149_, v_lt_150_, v_lo_151_, v_hi_152_);
lean_dec_ref(v_as_148_);
v_r_154_ = lean_box(v_res_153_);
return v_r_154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__0(lean_object* v_xs_x27_155_, lean_object* v_mid_156_, lean_object* v_toPure_157_, lean_object* v_v_158_){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = lean_array_fset(v_xs_x27_155_, v_mid_156_, v_v_158_);
v___x_160_ = lean_apply_2(v_toPure_157_, lean_box(0), v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__0___boxed(lean_object* v_xs_x27_161_, lean_object* v_mid_162_, lean_object* v_toPure_163_, lean_object* v_v_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__0(v_xs_x27_161_, v_mid_162_, v_toPure_163_, v_v_164_);
lean_dec(v_mid_162_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__1(lean_object* v_x_166_, lean_object* v_as_167_, lean_object* v_toPure_168_, lean_object* v_v_169_){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v_j_172_; lean_object* v_as_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_170_ = lean_unsigned_to_nat(1u);
v___x_171_ = lean_nat_add(v_x_166_, v___x_170_);
v_j_172_ = lean_array_get_size(v_as_167_);
v_as_173_ = lean_array_push(v_as_167_, v_v_169_);
v___x_174_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v___x_171_, v_as_173_, v_j_172_);
lean_dec(v___x_171_);
v___x_175_ = lean_apply_2(v_toPure_168_, lean_box(0), v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__1___boxed(lean_object* v_x_176_, lean_object* v_as_177_, lean_object* v_toPure_178_, lean_object* v_v_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__1(v_x_176_, v_as_177_, v_toPure_178_, v_v_179_);
lean_dec(v_x_176_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg(lean_object* v_inst_181_, lean_object* v_lt_182_, lean_object* v_merge_183_, lean_object* v_add_184_, lean_object* v_as_185_, lean_object* v_k_186_, lean_object* v_x_187_, lean_object* v_x_188_){
_start:
{
lean_object* v_toApplicative_189_; lean_object* v_toBind_190_; lean_object* v_toPure_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v_mid_194_; lean_object* v_midVal_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_toApplicative_189_ = lean_ctor_get(v_inst_181_, 0);
v_toBind_190_ = lean_ctor_get(v_inst_181_, 1);
v_toPure_191_ = lean_ctor_get(v_toApplicative_189_, 1);
v___x_192_ = lean_nat_add(v_x_187_, v_x_188_);
v___x_193_ = lean_unsigned_to_nat(1u);
v_mid_194_ = lean_nat_shiftr(v___x_192_, v___x_193_);
lean_dec(v___x_192_);
v_midVal_195_ = lean_array_fget_borrowed(v_as_185_, v_mid_194_);
lean_inc_ref(v_lt_182_);
lean_inc(v_k_186_);
lean_inc(v_midVal_195_);
v___x_196_ = lean_apply_2(v_lt_182_, v_midVal_195_, v_k_186_);
v___x_197_ = lean_unbox(v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; uint8_t v___x_199_; 
lean_dec(v_x_188_);
lean_inc_ref(v_lt_182_);
lean_inc(v_midVal_195_);
lean_inc(v_k_186_);
v___x_198_ = lean_apply_2(v_lt_182_, v_k_186_, v_midVal_195_);
v___x_199_ = lean_unbox(v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; uint8_t v___x_201_; 
lean_inc(v_toPure_191_);
lean_inc(v_toBind_190_);
lean_dec(v_x_187_);
lean_dec(v_k_186_);
lean_dec(v_add_184_);
lean_dec_ref(v_lt_182_);
lean_dec_ref(v_inst_181_);
v___x_200_ = lean_array_get_size(v_as_185_);
v___x_201_ = lean_nat_dec_lt(v_mid_194_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
lean_dec(v_mid_194_);
lean_dec(v_toBind_190_);
lean_dec(v_merge_183_);
v___x_202_ = lean_apply_2(v_toPure_191_, lean_box(0), v_as_185_);
return v___x_202_;
}
else
{
lean_object* v___x_203_; lean_object* v_xs_x27_204_; lean_object* v___f_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
lean_inc(v_midVal_195_);
v___x_203_ = lean_box(0);
v_xs_x27_204_ = lean_array_fset(v_as_185_, v_mid_194_, v___x_203_);
v___f_205_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_205_, 0, v_xs_x27_204_);
lean_closure_set(v___f_205_, 1, v_mid_194_);
lean_closure_set(v___f_205_, 2, v_toPure_191_);
v___x_206_ = lean_apply_1(v_merge_183_, v_midVal_195_);
v___x_207_ = lean_apply_4(v_toBind_190_, lean_box(0), lean_box(0), v___x_206_, v___f_205_);
return v___x_207_;
}
}
else
{
v_x_188_ = v_mid_194_;
goto _start;
}
}
else
{
uint8_t v___x_209_; 
v___x_209_ = lean_nat_dec_eq(v_mid_194_, v_x_187_);
if (v___x_209_ == 0)
{
lean_dec(v_x_187_);
v_x_187_ = v_mid_194_;
goto _start;
}
else
{
lean_object* v___f_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
lean_inc(v_toPure_191_);
lean_inc(v_toBind_190_);
lean_dec(v_mid_194_);
lean_dec(v_x_188_);
lean_dec(v_k_186_);
lean_dec(v_merge_183_);
lean_dec_ref(v_lt_182_);
lean_dec_ref(v_inst_181_);
v___f_211_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_211_, 0, v_x_187_);
lean_closure_set(v___f_211_, 1, v_as_185_);
lean_closure_set(v___f_211_, 2, v_toPure_191_);
v___x_212_ = lean_box(0);
v___x_213_ = lean_apply_1(v_add_184_, v___x_212_);
v___x_214_ = lean_apply_4(v_toBind_190_, lean_box(0), lean_box(0), v___x_213_, v___f_211_);
return v___x_214_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux(lean_object* v_00_u03b1_215_, lean_object* v_m_216_, lean_object* v_inst_217_, lean_object* v_lt_218_, lean_object* v_merge_219_, lean_object* v_add_220_, lean_object* v_as_221_, lean_object* v_k_222_, lean_object* v_x_223_, lean_object* v_x_224_, lean_object* v_x_225_, lean_object* v_x_226_){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg(v_inst_217_, v_lt_218_, v_merge_219_, v_add_220_, v_as_221_, v_k_222_, v_x_223_, v_x_224_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__0(lean_object* v_xs_x27_228_, lean_object* v___x_229_, lean_object* v_toPure_230_, lean_object* v_v_231_){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = lean_array_fset(v_xs_x27_228_, v___x_229_, v_v_231_);
v___x_233_ = lean_apply_2(v_toPure_230_, lean_box(0), v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__0___boxed(lean_object* v_xs_x27_234_, lean_object* v___x_235_, lean_object* v_toPure_236_, lean_object* v_v_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Array_binInsertM___redArg___lam__0(v_xs_x27_234_, v___x_235_, v_toPure_236_, v_v_237_);
lean_dec(v___x_235_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__2(lean_object* v_as_239_, lean_object* v_toPure_240_, lean_object* v_v_241_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_array_push(v_as_239_, v_v_241_);
v___x_243_ = lean_apply_2(v_toPure_240_, lean_box(0), v___x_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__1(lean_object* v_as_244_, lean_object* v___x_245_, lean_object* v___x_246_, lean_object* v_toPure_247_, lean_object* v_v_248_){
_start:
{
lean_object* v_as_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v_as_249_ = lean_array_push(v_as_244_, v_v_248_);
v___x_250_ = l___private_Init_Data_Array_Basic_0__Array_insertIdx_loop(lean_box(0), v___x_245_, v_as_249_, v___x_246_);
v___x_251_ = lean_apply_2(v_toPure_247_, lean_box(0), v___x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg___lam__1___boxed(lean_object* v_as_252_, lean_object* v___x_253_, lean_object* v___x_254_, lean_object* v_toPure_255_, lean_object* v_v_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l_Array_binInsertM___redArg___lam__1(v_as_252_, v___x_253_, v___x_254_, v_toPure_255_, v_v_256_);
lean_dec(v___x_253_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM___redArg(lean_object* v_inst_258_, lean_object* v_lt_259_, lean_object* v_merge_260_, lean_object* v_add_261_, lean_object* v_as_262_, lean_object* v_k_263_){
_start:
{
lean_object* v_toApplicative_264_; lean_object* v_toBind_265_; lean_object* v_toPure_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v_toApplicative_264_ = lean_ctor_get(v_inst_258_, 0);
v_toBind_265_ = lean_ctor_get(v_inst_258_, 1);
v_toPure_266_ = lean_ctor_get(v_toApplicative_264_, 1);
v___x_267_ = lean_array_get_size(v_as_262_);
v___x_268_ = lean_unsigned_to_nat(0u);
v___x_269_ = lean_nat_dec_eq(v___x_267_, v___x_268_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_270_ = lean_array_fget_borrowed(v_as_262_, v___x_268_);
lean_inc_ref(v_lt_259_);
lean_inc(v___x_270_);
lean_inc(v_k_263_);
v___x_271_ = lean_apply_2(v_lt_259_, v_k_263_, v___x_270_);
v___x_272_ = lean_unbox(v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; uint8_t v___x_274_; 
lean_inc_ref(v_lt_259_);
lean_inc(v_k_263_);
lean_inc(v___x_270_);
v___x_273_ = lean_apply_2(v_lt_259_, v___x_270_, v_k_263_);
v___x_274_ = lean_unbox(v___x_273_);
if (v___x_274_ == 0)
{
uint8_t v___x_275_; 
lean_inc(v_toPure_266_);
lean_inc(v_toBind_265_);
lean_dec(v_k_263_);
lean_dec(v_add_261_);
lean_dec_ref(v_lt_259_);
lean_dec_ref(v_inst_258_);
v___x_275_ = lean_nat_dec_lt(v___x_268_, v___x_267_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; 
lean_dec(v_toBind_265_);
lean_dec(v_merge_260_);
v___x_276_ = lean_apply_2(v_toPure_266_, lean_box(0), v_as_262_);
return v___x_276_;
}
else
{
lean_object* v___x_277_; lean_object* v_xs_x27_278_; lean_object* v___f_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
lean_inc(v___x_270_);
v___x_277_ = lean_box(0);
v_xs_x27_278_ = lean_array_fset(v_as_262_, v___x_268_, v___x_277_);
v___f_279_ = lean_alloc_closure((void*)(l_Array_binInsertM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_279_, 0, v_xs_x27_278_);
lean_closure_set(v___f_279_, 1, v___x_268_);
lean_closure_set(v___f_279_, 2, v_toPure_266_);
v___x_280_ = lean_apply_1(v_merge_260_, v___x_270_);
v___x_281_ = lean_apply_4(v_toBind_265_, lean_box(0), lean_box(0), v___x_280_, v___f_279_);
return v___x_281_;
}
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_282_ = lean_unsigned_to_nat(1u);
v___x_283_ = lean_nat_sub(v___x_267_, v___x_282_);
v___x_284_ = lean_array_fget_borrowed(v_as_262_, v___x_283_);
lean_inc_ref(v_lt_259_);
lean_inc(v_k_263_);
lean_inc(v___x_284_);
v___x_285_ = lean_apply_2(v_lt_259_, v___x_284_, v_k_263_);
v___x_286_ = lean_unbox(v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; uint8_t v___x_288_; 
lean_inc_ref(v_lt_259_);
lean_inc(v___x_284_);
lean_inc(v_k_263_);
v___x_287_ = lean_apply_2(v_lt_259_, v_k_263_, v___x_284_);
v___x_288_ = lean_unbox(v___x_287_);
if (v___x_288_ == 0)
{
uint8_t v___x_289_; 
lean_inc(v_toPure_266_);
lean_inc(v_toBind_265_);
lean_dec(v_k_263_);
lean_dec(v_add_261_);
lean_dec_ref(v_lt_259_);
lean_dec_ref(v_inst_258_);
v___x_289_ = lean_nat_dec_lt(v___x_283_, v___x_267_);
if (v___x_289_ == 0)
{
lean_object* v___x_290_; 
lean_dec(v___x_283_);
lean_dec(v_toBind_265_);
lean_dec(v_merge_260_);
v___x_290_ = lean_apply_2(v_toPure_266_, lean_box(0), v_as_262_);
return v___x_290_;
}
else
{
lean_object* v___x_291_; lean_object* v_xs_x27_292_; lean_object* v___f_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
lean_inc(v___x_284_);
v___x_291_ = lean_box(0);
v_xs_x27_292_ = lean_array_fset(v_as_262_, v___x_283_, v___x_291_);
v___f_293_ = lean_alloc_closure((void*)(l_Array_binInsertM___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_293_, 0, v_xs_x27_292_);
lean_closure_set(v___f_293_, 1, v___x_283_);
lean_closure_set(v___f_293_, 2, v_toPure_266_);
v___x_294_ = lean_apply_1(v_merge_260_, v___x_284_);
v___x_295_ = lean_apply_4(v_toBind_265_, lean_box(0), lean_box(0), v___x_294_, v___f_293_);
return v___x_295_;
}
}
else
{
lean_object* v___x_296_; 
v___x_296_ = l___private_Init_Data_Array_BinSearch_0__Array_binInsertAux___redArg(v_inst_258_, v_lt_259_, v_merge_260_, v_add_261_, v_as_262_, v_k_263_, v___x_268_, v___x_283_);
return v___x_296_;
}
}
else
{
lean_object* v___f_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
lean_inc(v_toPure_266_);
lean_inc(v_toBind_265_);
lean_dec(v___x_283_);
lean_dec(v_k_263_);
lean_dec(v_merge_260_);
lean_dec_ref(v_lt_259_);
lean_dec_ref(v_inst_258_);
v___f_297_ = lean_alloc_closure((void*)(l_Array_binInsertM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_297_, 0, v_as_262_);
lean_closure_set(v___f_297_, 1, v_toPure_266_);
v___x_298_ = lean_box(0);
v___x_299_ = lean_apply_1(v_add_261_, v___x_298_);
v___x_300_ = lean_apply_4(v_toBind_265_, lean_box(0), lean_box(0), v___x_299_, v___f_297_);
return v___x_300_;
}
}
}
else
{
lean_object* v___f_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
lean_inc(v_toPure_266_);
lean_inc(v_toBind_265_);
lean_dec(v_k_263_);
lean_dec(v_merge_260_);
lean_dec_ref(v_lt_259_);
lean_dec_ref(v_inst_258_);
v___f_301_ = lean_alloc_closure((void*)(l_Array_binInsertM___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_301_, 0, v_as_262_);
lean_closure_set(v___f_301_, 1, v___x_268_);
lean_closure_set(v___f_301_, 2, v___x_267_);
lean_closure_set(v___f_301_, 3, v_toPure_266_);
v___x_302_ = lean_box(0);
v___x_303_ = lean_apply_1(v_add_261_, v___x_302_);
v___x_304_ = lean_apply_4(v_toBind_265_, lean_box(0), lean_box(0), v___x_303_, v___f_301_);
return v___x_304_;
}
}
else
{
lean_object* v___f_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
lean_inc(v_toPure_266_);
lean_inc(v_toBind_265_);
lean_dec(v_k_263_);
lean_dec(v_merge_260_);
lean_dec_ref(v_lt_259_);
lean_dec_ref(v_inst_258_);
v___f_305_ = lean_alloc_closure((void*)(l_Array_binInsertM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_305_, 0, v_as_262_);
lean_closure_set(v___f_305_, 1, v_toPure_266_);
v___x_306_ = lean_box(0);
v___x_307_ = lean_apply_1(v_add_261_, v___x_306_);
v___x_308_ = lean_apply_4(v_toBind_265_, lean_box(0), lean_box(0), v___x_307_, v___f_305_);
return v___x_308_;
}
}
}
LEAN_EXPORT lean_object* l_Array_binInsertM(lean_object* v_00_u03b1_309_, lean_object* v_m_310_, lean_object* v_inst_311_, lean_object* v_lt_312_, lean_object* v_merge_313_, lean_object* v_add_314_, lean_object* v_as_315_, lean_object* v_k_316_){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Array_binInsertM___redArg(v_inst_311_, v_lt_312_, v_merge_313_, v_add_314_, v_as_315_, v_k_316_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__0(lean_object* v_k_318_, lean_object* v_x_319_){
_start:
{
lean_inc(v_k_318_);
return v_k_318_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__0___boxed(lean_object* v_k_320_, lean_object* v_x_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Array_binInsert___redArg___lam__0(v_k_320_, v_x_321_);
lean_dec(v_x_321_);
lean_dec(v_k_320_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__1(lean_object* v_k_323_, lean_object* v_x_324_){
_start:
{
lean_inc(v_k_323_);
return v_k_323_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsert___redArg___lam__1___boxed(lean_object* v_k_325_, lean_object* v_x_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_Array_binInsert___redArg___lam__1(v_k_325_, v_x_326_);
lean_dec(v_k_325_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsert___redArg(lean_object* v_lt_347_, lean_object* v_as_348_, lean_object* v_k_349_){
_start:
{
lean_object* v___f_350_; lean_object* v___f_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
lean_inc_n(v_k_349_, 2);
v___f_350_ = lean_alloc_closure((void*)(l_Array_binInsert___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_350_, 0, v_k_349_);
v___f_351_ = lean_alloc_closure((void*)(l_Array_binInsert___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_351_, 0, v_k_349_);
v___x_352_ = ((lean_object*)(l_Array_binInsert___redArg___closed__9));
v___x_353_ = l_Array_binInsertM___redArg(v___x_352_, v_lt_347_, v___f_350_, v___f_351_, v_as_348_, v_k_349_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Array_binInsert(lean_object* v_00_u03b1_354_, lean_object* v_lt_355_, lean_object* v_as_356_, lean_object* v_k_357_){
_start:
{
lean_object* v___f_358_; lean_object* v___f_359_; lean_object* v___x_360_; lean_object* v___x_361_; 
lean_inc_n(v_k_357_, 2);
v___f_358_ = lean_alloc_closure((void*)(l_Array_binInsert___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_358_, 0, v_k_357_);
v___f_359_ = lean_alloc_closure((void*)(l_Array_binInsert___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_359_, 0, v_k_357_);
v___x_360_ = ((lean_object*)(l_Array_binInsert___redArg___closed__9));
v___x_361_ = l_Array_binInsertM___redArg(v___x_360_, v_lt_355_, v___f_358_, v___f_359_, v_as_356_, v_k_357_);
return v___x_361_;
}
}
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Array_BinSearch(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Array_BinSearch(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Array_BinSearch(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_BinSearch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Array_BinSearch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Array_BinSearch(builtin);
}
#ifdef __cplusplus
}
#endif
