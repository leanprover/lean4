// Lean compiler output
// Module: Lean.Data.Markdown.Parser.Cursor
// Imports: public import Init.While public import Lean.Data.Markdown.Block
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
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_While_0__repeatM_erased___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_toEol___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_toEol(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_toEol___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_front_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_front_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_next(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_next___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__0 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__0_value;
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__1 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__1_value;
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__2 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__2_value;
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__3 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__3_value;
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__4 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__4_value;
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__5 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__5_value;
static const lean_closure_object l_Lean_Markdown_Cursor_advanceWhile___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__6 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__6_value;
static const lean_ctor_object l_Lean_Markdown_Cursor_advanceWhile___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__0_value),((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__1_value)}};
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__7 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__7_value;
static const lean_ctor_object l_Lean_Markdown_Cursor_advanceWhile___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__7_value),((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__2_value),((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__3_value),((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__4_value),((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__5_value)}};
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__8 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__8_value;
static const lean_ctor_object l_Lean_Markdown_Cursor_advanceWhile___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__8_value),((lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__6_value)}};
static const lean_object* l_Lean_Markdown_Cursor_advanceWhile___closed__9 = (const lean_object*)&l_Lean_Markdown_Cursor_advanceWhile___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isBlank(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isBlank___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_verbatimLine(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_verbatimLine___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine___redArg(lean_object* v_line_1_){
_start:
{
lean_object* v_startInclusive_2_; lean_object* v_endExclusive_3_; lean_object* v___x_4_; uint8_t v___x_5_; lean_object* v___x_6_; 
v_startInclusive_2_ = lean_ctor_get(v_line_1_, 0);
v_endExclusive_3_ = lean_ctor_get(v_line_1_, 1);
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = 0;
lean_inc(v_endExclusive_3_);
lean_inc(v_startInclusive_2_);
v___x_6_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_6_, 0, v_startInclusive_2_);
lean_ctor_set(v___x_6_, 1, v_endExclusive_3_);
lean_ctor_set(v___x_6_, 2, v___x_4_);
lean_ctor_set_uint8(v___x_6_, sizeof(void*)*3, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine___redArg___boxed(lean_object* v_line_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = l_Lean_Markdown_Cursor_ofLine___redArg(v_line_7_);
lean_dec_ref(v_line_7_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine(lean_object* v_s_9_, lean_object* v_line_10_){
_start:
{
lean_object* v_startInclusive_11_; lean_object* v_endExclusive_12_; lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___x_15_; 
v_startInclusive_11_ = lean_ctor_get(v_line_10_, 0);
v_endExclusive_12_ = lean_ctor_get(v_line_10_, 1);
v___x_13_ = lean_unsigned_to_nat(0u);
v___x_14_ = 0;
lean_inc(v_endExclusive_12_);
lean_inc(v_startInclusive_11_);
v___x_15_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_15_, 0, v_startInclusive_11_);
lean_ctor_set(v___x_15_, 1, v_endExclusive_12_);
lean_ctor_set(v___x_15_, 2, v___x_13_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*3, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_ofLine___boxed(lean_object* v_s_16_, lean_object* v_line_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Markdown_Cursor_ofLine(v_s_16_, v_line_17_);
lean_dec_ref(v_line_17_);
lean_dec_ref(v_s_16_);
return v_res_18_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isEmpty___redArg(lean_object* v_c_19_){
_start:
{
lean_object* v_pos_20_; lean_object* v_stop_21_; uint8_t v___x_22_; 
v_pos_20_ = lean_ctor_get(v_c_19_, 0);
v_stop_21_ = lean_ctor_get(v_c_19_, 1);
v___x_22_ = lean_nat_dec_le(v_stop_21_, v_pos_20_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isEmpty___redArg___boxed(lean_object* v_c_23_){
_start:
{
uint8_t v_res_24_; lean_object* v_r_25_; 
v_res_24_ = l_Lean_Markdown_Cursor_isEmpty___redArg(v_c_23_);
lean_dec_ref(v_c_23_);
v_r_25_ = lean_box(v_res_24_);
return v_r_25_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isEmpty(lean_object* v_s_26_, lean_object* v_c_27_){
_start:
{
lean_object* v_pos_28_; lean_object* v_stop_29_; uint8_t v___x_30_; 
v_pos_28_ = lean_ctor_get(v_c_27_, 0);
v_stop_29_ = lean_ctor_get(v_c_27_, 1);
v___x_30_ = lean_nat_dec_le(v_stop_29_, v_pos_28_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isEmpty___boxed(lean_object* v_s_31_, lean_object* v_c_32_){
_start:
{
uint8_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = l_Lean_Markdown_Cursor_isEmpty(v_s_31_, v_c_32_);
lean_dec_ref(v_c_32_);
lean_dec_ref(v_s_31_);
v_r_34_ = lean_box(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_toEol___redArg(lean_object* v_c_35_){
_start:
{
lean_object* v_pos_36_; lean_object* v_stop_37_; lean_object* v___x_38_; 
v_pos_36_ = lean_ctor_get(v_c_35_, 0);
lean_inc(v_pos_36_);
v_stop_37_ = lean_ctor_get(v_c_35_, 1);
lean_inc(v_stop_37_);
lean_dec_ref(v_c_35_);
v___x_38_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_36_, v_stop_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_toEol(lean_object* v_s_39_, lean_object* v_c_40_){
_start:
{
lean_object* v_pos_41_; lean_object* v_stop_42_; lean_object* v___x_43_; 
v_pos_41_ = lean_ctor_get(v_c_40_, 0);
lean_inc(v_pos_41_);
v_stop_42_ = lean_ctor_get(v_c_40_, 1);
lean_inc(v_stop_42_);
lean_dec_ref(v_c_40_);
v___x_43_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_41_, v_stop_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_toEol___boxed(lean_object* v_s_44_, lean_object* v_c_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_Markdown_Cursor_toEol(v_s_44_, v_c_45_);
lean_dec_ref(v_s_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab___redArg(lean_object* v_c_47_, lean_object* v_cols_48_){
_start:
{
lean_object* v_pos_49_; lean_object* v_stop_50_; lean_object* v_col_51_; lean_object* v___x_53_; uint8_t v_isShared_54_; uint8_t v_isSharedCheck_60_; 
v_pos_49_ = lean_ctor_get(v_c_47_, 0);
v_stop_50_ = lean_ctor_get(v_c_47_, 1);
v_col_51_ = lean_ctor_get(v_c_47_, 2);
v_isSharedCheck_60_ = !lean_is_exclusive(v_c_47_);
if (v_isSharedCheck_60_ == 0)
{
v___x_53_ = v_c_47_;
v_isShared_54_ = v_isSharedCheck_60_;
goto v_resetjp_52_;
}
else
{
lean_inc(v_col_51_);
lean_inc(v_stop_50_);
lean_inc(v_pos_49_);
lean_dec(v_c_47_);
v___x_53_ = lean_box(0);
v_isShared_54_ = v_isSharedCheck_60_;
goto v_resetjp_52_;
}
v_resetjp_52_:
{
lean_object* v___x_55_; uint8_t v___x_56_; lean_object* v___x_58_; 
v___x_55_ = lean_nat_add(v_col_51_, v_cols_48_);
lean_dec(v_col_51_);
v___x_56_ = 1;
if (v_isShared_54_ == 0)
{
lean_ctor_set(v___x_53_, 2, v___x_55_);
v___x_58_ = v___x_53_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v_pos_49_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v_stop_50_);
lean_ctor_set(v_reuseFailAlloc_59_, 2, v___x_55_);
v___x_58_ = v_reuseFailAlloc_59_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_ctor_set_uint8(v___x_58_, sizeof(void*)*3, v___x_56_);
return v___x_58_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab___redArg___boxed(lean_object* v_c_61_, lean_object* v_cols_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_Lean_Markdown_Cursor_intoTab___redArg(v_c_61_, v_cols_62_);
lean_dec(v_cols_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab(lean_object* v_s_64_, lean_object* v_c_65_, lean_object* v_cols_66_){
_start:
{
lean_object* v_pos_67_; lean_object* v_stop_68_; lean_object* v_col_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_78_; 
v_pos_67_ = lean_ctor_get(v_c_65_, 0);
v_stop_68_ = lean_ctor_get(v_c_65_, 1);
v_col_69_ = lean_ctor_get(v_c_65_, 2);
v_isSharedCheck_78_ = !lean_is_exclusive(v_c_65_);
if (v_isSharedCheck_78_ == 0)
{
v___x_71_ = v_c_65_;
v_isShared_72_ = v_isSharedCheck_78_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_col_69_);
lean_inc(v_stop_68_);
lean_inc(v_pos_67_);
lean_dec(v_c_65_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_78_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v___x_73_; uint8_t v___x_74_; lean_object* v___x_76_; 
v___x_73_ = lean_nat_add(v_col_69_, v_cols_66_);
lean_dec(v_col_69_);
v___x_74_ = 1;
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 2, v___x_73_);
v___x_76_ = v___x_71_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_pos_67_);
lean_ctor_set(v_reuseFailAlloc_77_, 1, v_stop_68_);
lean_ctor_set(v_reuseFailAlloc_77_, 2, v___x_73_);
v___x_76_ = v_reuseFailAlloc_77_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_ctor_set_uint8(v___x_76_, sizeof(void*)*3, v___x_74_);
return v___x_76_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_intoTab___boxed(lean_object* v_s_79_, lean_object* v_c_80_, lean_object* v_cols_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l_Lean_Markdown_Cursor_intoTab(v_s_79_, v_c_80_, v_cols_81_);
lean_dec(v_cols_81_);
lean_dec_ref(v_s_79_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_front_x3f(lean_object* v_s_83_, lean_object* v_c_84_){
_start:
{
lean_object* v_pos_85_; lean_object* v_stop_86_; lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v___x_89_; 
v_pos_85_ = lean_ctor_get(v_c_84_, 0);
v_stop_86_ = lean_ctor_get(v_c_84_, 1);
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_add(v_pos_85_, v___x_87_);
v___x_89_ = lean_nat_dec_le(v___x_88_, v_stop_86_);
lean_dec(v___x_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; 
v___x_90_ = lean_box(0);
return v___x_90_;
}
else
{
lean_object* v_str_91_; lean_object* v_startInclusive_92_; lean_object* v_endExclusive_93_; lean_object* v___x_94_; uint8_t v_decide_95_; 
v_str_91_ = lean_ctor_get(v_s_83_, 0);
v_startInclusive_92_ = lean_ctor_get(v_s_83_, 1);
v_endExclusive_93_ = lean_ctor_get(v_s_83_, 2);
v___x_94_ = lean_nat_sub(v_endExclusive_93_, v_startInclusive_92_);
v_decide_95_ = lean_nat_dec_eq(v_pos_85_, v___x_94_);
lean_dec(v___x_94_);
if (v_decide_95_ == 0)
{
lean_object* v___x_96_; uint32_t v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_96_ = lean_nat_add(v_startInclusive_92_, v_pos_85_);
v___x_97_ = lean_string_utf8_get_fast(v_str_91_, v___x_96_);
lean_dec(v___x_96_);
v___x_98_ = lean_box_uint32(v___x_97_);
v___x_99_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_box(0);
return v___x_100_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_front_x3f___boxed(lean_object* v_s_101_, lean_object* v_c_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_Markdown_Cursor_front_x3f(v_s_101_, v_c_102_);
lean_dec_ref(v_c_102_);
lean_dec_ref(v_s_101_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_next(lean_object* v_s_104_, lean_object* v_c_105_){
_start:
{
lean_object* v_pos_106_; lean_object* v_stop_107_; lean_object* v_col_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_pos_106_ = lean_ctor_get(v_c_105_, 0);
v_stop_107_ = lean_ctor_get(v_c_105_, 1);
v_col_108_ = lean_ctor_get(v_c_105_, 2);
v___x_109_ = lean_unsigned_to_nat(1u);
v___x_110_ = lean_nat_add(v_pos_106_, v___x_109_);
v___x_111_ = lean_nat_dec_le(v___x_110_, v_stop_107_);
lean_dec(v___x_110_);
if (v___x_111_ == 0)
{
return v_c_105_;
}
else
{
lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_125_; 
lean_inc(v_col_108_);
lean_inc(v_stop_107_);
lean_inc(v_pos_106_);
v_isSharedCheck_125_ = !lean_is_exclusive(v_c_105_);
if (v_isSharedCheck_125_ == 0)
{
lean_object* v_unused_126_; lean_object* v_unused_127_; lean_object* v_unused_128_; 
v_unused_126_ = lean_ctor_get(v_c_105_, 2);
lean_dec(v_unused_126_);
v_unused_127_ = lean_ctor_get(v_c_105_, 1);
lean_dec(v_unused_127_);
v_unused_128_ = lean_ctor_get(v_c_105_, 0);
lean_dec(v_unused_128_);
v___x_113_ = v_c_105_;
v_isShared_114_ = v_isSharedCheck_125_;
goto v_resetjp_112_;
}
else
{
lean_dec(v_c_105_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_125_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v_str_115_; lean_object* v_startInclusive_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; lean_object* v___x_123_; 
v_str_115_ = lean_ctor_get(v_s_104_, 0);
v_startInclusive_116_ = lean_ctor_get(v_s_104_, 1);
v___x_117_ = lean_nat_add(v_startInclusive_116_, v_pos_106_);
lean_dec(v_pos_106_);
v___x_118_ = lean_string_utf8_next_fast(v_str_115_, v___x_117_);
lean_dec(v___x_117_);
v___x_119_ = lean_nat_sub(v___x_118_, v_startInclusive_116_);
v___x_120_ = lean_nat_add(v_col_108_, v___x_109_);
lean_dec(v_col_108_);
v___x_121_ = 0;
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 2, v___x_120_);
lean_ctor_set(v___x_113_, 0, v___x_119_);
v___x_123_ = v___x_113_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_stop_107_);
lean_ctor_set(v_reuseFailAlloc_124_, 2, v___x_120_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*3, v___x_121_);
return v___x_123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_next___boxed(lean_object* v_s_129_, lean_object* v_c_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_Markdown_Cursor_next(v_s_129_, v_c_130_);
lean_dec_ref(v_s_129_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile___lam__0(lean_object* v_s_132_, lean_object* v_pred_133_, lean_object* v_b_134_){
_start:
{
lean_object* v_fst_135_; lean_object* v_snd_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_180_; 
v_fst_135_ = lean_ctor_get(v_b_134_, 0);
v_snd_136_ = lean_ctor_get(v_b_134_, 1);
v_isSharedCheck_180_ = !lean_is_exclusive(v_b_134_);
if (v_isSharedCheck_180_ == 0)
{
v___x_138_ = v_b_134_;
v_isShared_139_ = v_isSharedCheck_180_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_snd_136_);
lean_inc(v_fst_135_);
lean_dec(v_b_134_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_180_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v_pos_140_; lean_object* v_stop_141_; lean_object* v_col_142_; lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v_pos_140_ = lean_ctor_get(v_fst_135_, 0);
v_stop_141_ = lean_ctor_get(v_fst_135_, 1);
v_col_142_ = lean_ctor_get(v_fst_135_, 2);
v___x_143_ = lean_unsigned_to_nat(1u);
v___x_144_ = lean_nat_add(v_pos_140_, v___x_143_);
v___x_145_ = lean_nat_dec_le(v___x_144_, v_stop_141_);
lean_dec(v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_147_; 
lean_dec_ref(v_pred_133_);
if (v_isShared_139_ == 0)
{
v___x_147_ = v___x_138_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_fst_135_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_snd_136_);
v___x_147_ = v_reuseFailAlloc_149_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_148_; 
v___x_148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_148_, 0, v___x_147_);
return v___x_148_;
}
}
else
{
lean_object* v_str_150_; lean_object* v_startInclusive_151_; lean_object* v___x_152_; uint32_t v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; 
v_str_150_ = lean_ctor_get(v_s_132_, 0);
v_startInclusive_151_ = lean_ctor_get(v_s_132_, 1);
v___x_152_ = lean_nat_add(v_startInclusive_151_, v_pos_140_);
v___x_153_ = lean_string_utf8_get_fast(v_str_150_, v___x_152_);
v___x_154_ = lean_box_uint32(v___x_153_);
v___x_155_ = lean_apply_1(v_pred_133_, v___x_154_);
v___x_156_ = lean_unbox(v___x_155_);
if (v___x_156_ == 0)
{
lean_object* v___x_158_; 
lean_dec(v___x_152_);
if (v_isShared_139_ == 0)
{
v___x_158_ = v___x_138_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_fst_135_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_snd_136_);
v___x_158_ = v_reuseFailAlloc_160_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_159_; 
v___x_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
return v___x_159_;
}
}
else
{
lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_176_; 
lean_inc(v_col_142_);
lean_inc(v_stop_141_);
v_isSharedCheck_176_ = !lean_is_exclusive(v_fst_135_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; 
v_unused_177_ = lean_ctor_get(v_fst_135_, 2);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_fst_135_, 1);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_fst_135_, 0);
lean_dec(v_unused_179_);
v___x_162_ = v_fst_135_;
v_isShared_163_ = v_isSharedCheck_176_;
goto v_resetjp_161_;
}
else
{
lean_dec(v_fst_135_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_176_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
uint8_t v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_164_ = 0;
v___x_165_ = lean_nat_add(v_snd_136_, v___x_143_);
lean_dec(v_snd_136_);
v___x_166_ = lean_string_utf8_next_fast(v_str_150_, v___x_152_);
lean_dec(v___x_152_);
v___x_167_ = lean_nat_sub(v___x_166_, v_startInclusive_151_);
v___x_168_ = lean_nat_add(v_col_142_, v___x_143_);
lean_dec(v_col_142_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 2, v___x_168_);
lean_ctor_set(v___x_162_, 0, v___x_167_);
v___x_170_ = v___x_162_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_167_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_stop_141_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v___x_168_);
v___x_170_ = v_reuseFailAlloc_175_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_172_; 
lean_ctor_set_uint8(v___x_170_, sizeof(void*)*3, v___x_164_);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v___x_165_);
lean_ctor_set(v___x_138_, 0, v___x_170_);
v___x_172_ = v___x_138_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_170_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v___x_165_);
v___x_172_ = v_reuseFailAlloc_174_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_object* v___x_173_; 
v___x_173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
return v___x_173_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile___lam__0___boxed(lean_object* v_s_181_, lean_object* v_pred_182_, lean_object* v_b_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_Markdown_Cursor_advanceWhile___lam__0(v_s_181_, v_pred_182_, v_b_183_);
lean_dec_ref(v_s_181_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile(lean_object* v_s_204_, lean_object* v_c_205_, lean_object* v_pred_206_){
_start:
{
lean_object* v___f_207_; lean_object* v___x_208_; lean_object* v_count_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v_fst_212_; lean_object* v_snd_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_220_; 
v___f_207_ = lean_alloc_closure((void*)(l_Lean_Markdown_Cursor_advanceWhile___lam__0___boxed), 3, 2);
lean_closure_set(v___f_207_, 0, v_s_204_);
lean_closure_set(v___f_207_, 1, v_pred_206_);
v___x_208_ = ((lean_object*)(l_Lean_Markdown_Cursor_advanceWhile___closed__9));
v_count_209_ = lean_unsigned_to_nat(0u);
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v_c_205_);
lean_ctor_set(v___x_210_, 1, v_count_209_);
v___x_211_ = l___private_Init_While_0__repeatM_erased___redArg(v___x_208_, v___f_207_, v___x_210_);
v_fst_212_ = lean_ctor_get(v___x_211_, 0);
v_snd_213_ = lean_ctor_get(v___x_211_, 1);
v_isSharedCheck_220_ = !lean_is_exclusive(v___x_211_);
if (v_isSharedCheck_220_ == 0)
{
v___x_215_ = v___x_211_;
v_isShared_216_ = v_isSharedCheck_220_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_snd_213_);
lean_inc(v_fst_212_);
lean_dec(v___x_211_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_220_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v___x_218_; 
if (v_isShared_216_ == 0)
{
v___x_218_ = v___x_215_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_fst_212_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_snd_213_);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
return v___x_218_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(lean_object* v_s_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_fst_223_; lean_object* v_snd_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_257_; 
v_fst_223_ = lean_ctor_get(v_a_222_, 0);
v_snd_224_ = lean_ctor_get(v_a_222_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_a_222_);
if (v_isSharedCheck_257_ == 0)
{
v___x_226_ = v_a_222_;
v_isShared_227_ = v_isSharedCheck_257_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_snd_224_);
lean_inc(v_fst_223_);
lean_dec(v_a_222_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_257_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v_pos_228_; lean_object* v_stop_229_; lean_object* v_col_230_; lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; 
v_pos_228_ = lean_ctor_get(v_fst_223_, 0);
v_stop_229_ = lean_ctor_get(v_fst_223_, 1);
v_col_230_ = lean_ctor_get(v_fst_223_, 2);
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_add(v_pos_228_, v___x_231_);
v___x_233_ = lean_nat_dec_le(v___x_232_, v_stop_229_);
lean_dec(v___x_232_);
if (v___x_233_ == 0)
{
lean_object* v___x_235_; 
if (v_isShared_227_ == 0)
{
v___x_235_ = v___x_226_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_fst_223_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_snd_224_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
else
{
lean_object* v_str_237_; lean_object* v_startInclusive_238_; lean_object* v___x_239_; uint32_t v___x_251_; uint32_t v___x_252_; uint8_t v___x_253_; 
v_str_237_ = lean_ctor_get(v_s_221_, 0);
v_startInclusive_238_ = lean_ctor_get(v_s_221_, 1);
v___x_239_ = lean_nat_add(v_startInclusive_238_, v_pos_228_);
v___x_251_ = lean_string_utf8_get_fast(v_str_237_, v___x_239_);
v___x_252_ = 32;
v___x_253_ = lean_uint32_dec_eq(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
uint32_t v___x_254_; uint8_t v___x_255_; 
v___x_254_ = 9;
v___x_255_ = lean_uint32_dec_eq(v___x_251_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; 
lean_dec(v___x_239_);
lean_del_object(v___x_226_);
v___x_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_256_, 0, v_fst_223_);
lean_ctor_set(v___x_256_, 1, v_snd_224_);
return v___x_256_;
}
else
{
lean_inc(v_col_230_);
lean_inc(v_stop_229_);
lean_dec(v_fst_223_);
goto v___jp_240_;
}
}
else
{
lean_inc(v_col_230_);
lean_inc(v_stop_229_);
lean_dec(v_fst_223_);
goto v___jp_240_;
}
v___jp_240_:
{
uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
v___x_241_ = 0;
v___x_242_ = lean_nat_add(v_snd_224_, v___x_231_);
lean_dec(v_snd_224_);
v___x_243_ = lean_string_utf8_next_fast(v_str_237_, v___x_239_);
lean_dec(v___x_239_);
v___x_244_ = lean_nat_sub(v___x_243_, v_startInclusive_238_);
v___x_245_ = lean_nat_add(v_col_230_, v___x_231_);
lean_dec(v_col_230_);
v___x_246_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_246_, 0, v___x_244_);
lean_ctor_set(v___x_246_, 1, v_stop_229_);
lean_ctor_set(v___x_246_, 2, v___x_245_);
lean_ctor_set_uint8(v___x_246_, sizeof(void*)*3, v___x_241_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 1, v___x_242_);
lean_ctor_set(v___x_226_, 0, v___x_246_);
v___x_248_ = v___x_226_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v___x_242_);
v___x_248_ = v_reuseFailAlloc_250_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
v_a_222_ = v___x_248_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg___boxed(lean_object* v_s_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(v_s_258_, v_a_259_);
lean_dec_ref(v_s_258_);
return v_res_260_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isBlank(lean_object* v_s_261_, lean_object* v_c_262_){
_start:
{
lean_object* v_count_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v_fst_266_; lean_object* v_pos_267_; lean_object* v_stop_268_; uint8_t v___x_269_; 
v_count_263_ = lean_unsigned_to_nat(0u);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v_c_262_);
lean_ctor_set(v___x_264_, 1, v_count_263_);
v___x_265_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(v_s_261_, v___x_264_);
v_fst_266_ = lean_ctor_get(v___x_265_, 0);
lean_inc(v_fst_266_);
lean_dec_ref(v___x_265_);
v_pos_267_ = lean_ctor_get(v_fst_266_, 0);
lean_inc(v_pos_267_);
v_stop_268_ = lean_ctor_get(v_fst_266_, 1);
lean_inc(v_stop_268_);
lean_dec(v_fst_266_);
v___x_269_ = lean_nat_dec_le(v_stop_268_, v_pos_267_);
lean_dec(v_pos_267_);
lean_dec(v_stop_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isBlank___boxed(lean_object* v_s_270_, lean_object* v_c_271_){
_start:
{
uint8_t v_res_272_; lean_object* v_r_273_; 
v_res_272_ = l_Lean_Markdown_Cursor_isBlank(v_s_270_, v_c_271_);
lean_dec_ref(v_s_270_);
v_r_273_ = lean_box(v_res_272_);
return v_r_273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0(lean_object* v_s_274_, lean_object* v_inst_275_, lean_object* v_a_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(v_s_274_, v_a_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___boxed(lean_object* v_s_278_, lean_object* v_inst_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0(v_s_278_, v_inst_279_, v_a_280_);
lean_dec_ref(v_s_278_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_verbatimLine(lean_object* v_s_282_, lean_object* v_c_283_){
_start:
{
lean_object* v_pos_284_; lean_object* v_stop_285_; lean_object* v_col_286_; uint8_t v_partialTab_287_; lean_object* v_pos_289_; 
v_pos_284_ = lean_ctor_get(v_c_283_, 0);
lean_inc(v_pos_284_);
v_stop_285_ = lean_ctor_get(v_c_283_, 1);
lean_inc(v_stop_285_);
v_col_286_ = lean_ctor_get(v_c_283_, 2);
lean_inc(v_col_286_);
v_partialTab_287_ = lean_ctor_get_uint8(v_c_283_, sizeof(void*)*3);
lean_dec_ref(v_c_283_);
if (v_partialTab_287_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
lean_dec(v_col_286_);
v___x_295_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_284_, v_stop_285_);
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_295_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
return v___x_297_;
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_298_ = lean_unsigned_to_nat(1u);
v___x_299_ = lean_nat_add(v_pos_284_, v___x_298_);
v___x_300_ = lean_nat_dec_le(v___x_299_, v_stop_285_);
lean_dec(v___x_299_);
if (v___x_300_ == 0)
{
v_pos_289_ = v_pos_284_;
goto v___jp_288_;
}
else
{
lean_object* v_str_301_; lean_object* v_startInclusive_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v_str_301_ = lean_ctor_get(v_s_282_, 0);
v_startInclusive_302_ = lean_ctor_get(v_s_282_, 1);
v___x_303_ = lean_nat_add(v_startInclusive_302_, v_pos_284_);
lean_dec(v_pos_284_);
v___x_304_ = lean_string_utf8_next_fast(v_str_301_, v___x_303_);
lean_dec(v___x_303_);
v___x_305_ = lean_nat_sub(v___x_304_, v_startInclusive_302_);
v_pos_289_ = v___x_305_;
goto v___jp_288_;
}
}
v___jp_288_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_290_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_289_, v_stop_285_);
v___x_291_ = lean_unsigned_to_nat(4u);
v___x_292_ = lean_nat_mod(v_col_286_, v___x_291_);
lean_dec(v_col_286_);
v___x_293_ = lean_nat_sub(v___x_291_, v___x_292_);
lean_dec(v___x_292_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_290_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
return v___x_294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_verbatimLine___boxed(lean_object* v_s_306_, lean_object* v_c_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_306_, v_c_307_);
lean_dec_ref(v_s_306_);
return v_res_308_;
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Block(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Cursor(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Parser_Cursor(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Block(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Parser_Cursor(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Cursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Parser_Cursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Parser_Cursor(builtin);
}
#ifdef __cplusplus
}
#endif
