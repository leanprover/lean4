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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
lean_object* v_pos_85_; lean_object* v_stop_86_; uint8_t v___x_87_; 
v_pos_85_ = lean_ctor_get(v_c_84_, 0);
v_stop_86_ = lean_ctor_get(v_c_84_, 1);
v___x_87_ = lean_nat_dec_lt(v_pos_85_, v_stop_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; 
v___x_88_ = lean_box(0);
return v___x_88_;
}
else
{
lean_object* v_str_89_; lean_object* v_startInclusive_90_; lean_object* v_endExclusive_91_; lean_object* v___x_92_; uint8_t v_decide_93_; 
v_str_89_ = lean_ctor_get(v_s_83_, 0);
v_startInclusive_90_ = lean_ctor_get(v_s_83_, 1);
v_endExclusive_91_ = lean_ctor_get(v_s_83_, 2);
v___x_92_ = lean_nat_sub(v_endExclusive_91_, v_startInclusive_90_);
v_decide_93_ = lean_nat_dec_eq(v_pos_85_, v___x_92_);
lean_dec(v___x_92_);
if (v_decide_93_ == 0)
{
lean_object* v___x_94_; uint32_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_94_ = lean_nat_add(v_startInclusive_90_, v_pos_85_);
v___x_95_ = lean_string_utf8_get_fast(v_str_89_, v___x_94_);
lean_dec(v___x_94_);
v___x_96_ = lean_box_uint32(v___x_95_);
v___x_97_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
return v___x_97_;
}
else
{
lean_object* v___x_98_; 
v___x_98_ = lean_box(0);
return v___x_98_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_front_x3f___boxed(lean_object* v_s_99_, lean_object* v_c_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l_Lean_Markdown_Cursor_front_x3f(v_s_99_, v_c_100_);
lean_dec_ref(v_c_100_);
lean_dec_ref(v_s_99_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_next(lean_object* v_s_102_, lean_object* v_c_103_){
_start:
{
lean_object* v_pos_104_; lean_object* v_stop_105_; lean_object* v_col_106_; uint8_t v___x_107_; 
v_pos_104_ = lean_ctor_get(v_c_103_, 0);
v_stop_105_ = lean_ctor_get(v_c_103_, 1);
v_col_106_ = lean_ctor_get(v_c_103_, 2);
v___x_107_ = lean_nat_dec_lt(v_pos_104_, v_stop_105_);
if (v___x_107_ == 0)
{
return v_c_103_;
}
else
{
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_122_; 
lean_inc(v_col_106_);
lean_inc(v_stop_105_);
lean_inc(v_pos_104_);
v_isSharedCheck_122_ = !lean_is_exclusive(v_c_103_);
if (v_isSharedCheck_122_ == 0)
{
lean_object* v_unused_123_; lean_object* v_unused_124_; lean_object* v_unused_125_; 
v_unused_123_ = lean_ctor_get(v_c_103_, 2);
lean_dec(v_unused_123_);
v_unused_124_ = lean_ctor_get(v_c_103_, 1);
lean_dec(v_unused_124_);
v_unused_125_ = lean_ctor_get(v_c_103_, 0);
lean_dec(v_unused_125_);
v___x_109_ = v_c_103_;
v_isShared_110_ = v_isSharedCheck_122_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_c_103_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_122_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_str_111_; lean_object* v_startInclusive_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; lean_object* v___x_120_; 
v_str_111_ = lean_ctor_get(v_s_102_, 0);
v_startInclusive_112_ = lean_ctor_get(v_s_102_, 1);
v___x_113_ = lean_nat_add(v_startInclusive_112_, v_pos_104_);
lean_dec(v_pos_104_);
v___x_114_ = lean_string_utf8_next_fast(v_str_111_, v___x_113_);
lean_dec(v___x_113_);
v___x_115_ = lean_nat_sub(v___x_114_, v_startInclusive_112_);
v___x_116_ = lean_unsigned_to_nat(1u);
v___x_117_ = lean_nat_add(v_col_106_, v___x_116_);
lean_dec(v_col_106_);
v___x_118_ = 0;
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 2, v___x_117_);
lean_ctor_set(v___x_109_, 0, v___x_115_);
v___x_120_ = v___x_109_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_121_, 1, v_stop_105_);
lean_ctor_set(v_reuseFailAlloc_121_, 2, v___x_117_);
v___x_120_ = v_reuseFailAlloc_121_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_ctor_set_uint8(v___x_120_, sizeof(void*)*3, v___x_118_);
return v___x_120_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_next___boxed(lean_object* v_s_126_, lean_object* v_c_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_Markdown_Cursor_next(v_s_126_, v_c_127_);
lean_dec_ref(v_s_126_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile___lam__0(lean_object* v_s_129_, lean_object* v_pred_130_, lean_object* v_b_131_){
_start:
{
lean_object* v_fst_132_; lean_object* v_snd_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_176_; 
v_fst_132_ = lean_ctor_get(v_b_131_, 0);
v_snd_133_ = lean_ctor_get(v_b_131_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v_b_131_);
if (v_isSharedCheck_176_ == 0)
{
v___x_135_ = v_b_131_;
v_isShared_136_ = v_isSharedCheck_176_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_snd_133_);
lean_inc(v_fst_132_);
lean_dec(v_b_131_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_176_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v_pos_137_; lean_object* v_stop_138_; lean_object* v_col_139_; uint8_t v___x_140_; 
v_pos_137_ = lean_ctor_get(v_fst_132_, 0);
v_stop_138_ = lean_ctor_get(v_fst_132_, 1);
v_col_139_ = lean_ctor_get(v_fst_132_, 2);
v___x_140_ = lean_nat_dec_lt(v_pos_137_, v_stop_138_);
if (v___x_140_ == 0)
{
lean_object* v___x_142_; 
lean_dec_ref(v_pred_130_);
if (v_isShared_136_ == 0)
{
v___x_142_ = v___x_135_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_fst_132_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_snd_133_);
v___x_142_ = v_reuseFailAlloc_144_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_143_; 
v___x_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_143_, 0, v___x_142_);
return v___x_143_;
}
}
else
{
lean_object* v_str_145_; lean_object* v_startInclusive_146_; lean_object* v___x_147_; uint32_t v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v_str_145_ = lean_ctor_get(v_s_129_, 0);
v_startInclusive_146_ = lean_ctor_get(v_s_129_, 1);
v___x_147_ = lean_nat_add(v_startInclusive_146_, v_pos_137_);
v___x_148_ = lean_string_utf8_get_fast(v_str_145_, v___x_147_);
v___x_149_ = lean_box_uint32(v___x_148_);
v___x_150_ = lean_apply_1(v_pred_130_, v___x_149_);
v___x_151_ = lean_unbox(v___x_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_153_; 
lean_dec(v___x_147_);
if (v_isShared_136_ == 0)
{
v___x_153_ = v___x_135_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_fst_132_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_snd_133_);
v___x_153_ = v_reuseFailAlloc_155_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
lean_object* v___x_154_; 
v___x_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
return v___x_154_;
}
}
else
{
lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_172_; 
lean_inc(v_col_139_);
lean_inc(v_stop_138_);
v_isSharedCheck_172_ = !lean_is_exclusive(v_fst_132_);
if (v_isSharedCheck_172_ == 0)
{
lean_object* v_unused_173_; lean_object* v_unused_174_; lean_object* v_unused_175_; 
v_unused_173_ = lean_ctor_get(v_fst_132_, 2);
lean_dec(v_unused_173_);
v_unused_174_ = lean_ctor_get(v_fst_132_, 1);
lean_dec(v_unused_174_);
v_unused_175_ = lean_ctor_get(v_fst_132_, 0);
lean_dec(v_unused_175_);
v___x_157_ = v_fst_132_;
v_isShared_158_ = v_isSharedCheck_172_;
goto v_resetjp_156_;
}
else
{
lean_dec(v_fst_132_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_172_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
uint8_t v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_159_ = 0;
v___x_160_ = lean_unsigned_to_nat(1u);
v___x_161_ = lean_nat_add(v_snd_133_, v___x_160_);
lean_dec(v_snd_133_);
v___x_162_ = lean_string_utf8_next_fast(v_str_145_, v___x_147_);
lean_dec(v___x_147_);
v___x_163_ = lean_nat_sub(v___x_162_, v_startInclusive_146_);
v___x_164_ = lean_nat_add(v_col_139_, v___x_160_);
lean_dec(v_col_139_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 2, v___x_164_);
lean_ctor_set(v___x_157_, 0, v___x_163_);
v___x_166_ = v___x_157_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_stop_138_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v___x_164_);
v___x_166_ = v_reuseFailAlloc_171_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_168_; 
lean_ctor_set_uint8(v___x_166_, sizeof(void*)*3, v___x_159_);
if (v_isShared_136_ == 0)
{
lean_ctor_set(v___x_135_, 1, v___x_161_);
lean_ctor_set(v___x_135_, 0, v___x_166_);
v___x_168_ = v___x_135_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v___x_161_);
v___x_168_ = v_reuseFailAlloc_170_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; 
v___x_169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
return v___x_169_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile___lam__0___boxed(lean_object* v_s_177_, lean_object* v_pred_178_, lean_object* v_b_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_Markdown_Cursor_advanceWhile___lam__0(v_s_177_, v_pred_178_, v_b_179_);
lean_dec_ref(v_s_177_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_advanceWhile(lean_object* v_s_200_, lean_object* v_c_201_, lean_object* v_pred_202_){
_start:
{
lean_object* v___f_203_; lean_object* v___x_204_; lean_object* v_count_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v_fst_208_; lean_object* v_snd_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_216_; 
v___f_203_ = lean_alloc_closure((void*)(l_Lean_Markdown_Cursor_advanceWhile___lam__0___boxed), 3, 2);
lean_closure_set(v___f_203_, 0, v_s_200_);
lean_closure_set(v___f_203_, 1, v_pred_202_);
v___x_204_ = ((lean_object*)(l_Lean_Markdown_Cursor_advanceWhile___closed__9));
v_count_205_ = lean_unsigned_to_nat(0u);
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v_c_201_);
lean_ctor_set(v___x_206_, 1, v_count_205_);
v___x_207_ = l___private_Init_While_0__repeatM_erased___redArg(v___x_204_, v___f_203_, v___x_206_);
v_fst_208_ = lean_ctor_get(v___x_207_, 0);
v_snd_209_ = lean_ctor_get(v___x_207_, 1);
v_isSharedCheck_216_ = !lean_is_exclusive(v___x_207_);
if (v_isSharedCheck_216_ == 0)
{
v___x_211_ = v___x_207_;
v_isShared_212_ = v_isSharedCheck_216_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_snd_209_);
lean_inc(v_fst_208_);
lean_dec(v___x_207_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_216_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_214_; 
if (v_isShared_212_ == 0)
{
v___x_214_ = v___x_211_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_fst_208_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_snd_209_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(lean_object* v_s_217_, lean_object* v_a_218_){
_start:
{
lean_object* v_fst_219_; lean_object* v_snd_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_252_; 
v_fst_219_ = lean_ctor_get(v_a_218_, 0);
v_snd_220_ = lean_ctor_get(v_a_218_, 1);
v_isSharedCheck_252_ = !lean_is_exclusive(v_a_218_);
if (v_isSharedCheck_252_ == 0)
{
v___x_222_ = v_a_218_;
v_isShared_223_ = v_isSharedCheck_252_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_snd_220_);
lean_inc(v_fst_219_);
lean_dec(v_a_218_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_252_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v_pos_224_; lean_object* v_stop_225_; lean_object* v_col_226_; uint8_t v___x_227_; 
v_pos_224_ = lean_ctor_get(v_fst_219_, 0);
v_stop_225_ = lean_ctor_get(v_fst_219_, 1);
v_col_226_ = lean_ctor_get(v_fst_219_, 2);
v___x_227_ = lean_nat_dec_lt(v_pos_224_, v_stop_225_);
if (v___x_227_ == 0)
{
lean_object* v___x_229_; 
if (v_isShared_223_ == 0)
{
v___x_229_ = v___x_222_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_fst_219_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v_snd_220_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
else
{
lean_object* v_str_231_; lean_object* v_startInclusive_232_; lean_object* v___x_233_; uint32_t v___x_246_; uint32_t v___x_247_; uint8_t v___x_248_; 
v_str_231_ = lean_ctor_get(v_s_217_, 0);
v_startInclusive_232_ = lean_ctor_get(v_s_217_, 1);
v___x_233_ = lean_nat_add(v_startInclusive_232_, v_pos_224_);
v___x_246_ = lean_string_utf8_get_fast(v_str_231_, v___x_233_);
v___x_247_ = 32;
v___x_248_ = lean_uint32_dec_eq(v___x_246_, v___x_247_);
if (v___x_248_ == 0)
{
uint32_t v___x_249_; uint8_t v___x_250_; 
v___x_249_ = 9;
v___x_250_ = lean_uint32_dec_eq(v___x_246_, v___x_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; 
lean_dec(v___x_233_);
lean_del_object(v___x_222_);
v___x_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_251_, 0, v_fst_219_);
lean_ctor_set(v___x_251_, 1, v_snd_220_);
return v___x_251_;
}
else
{
lean_inc(v_col_226_);
lean_inc(v_stop_225_);
lean_dec(v_fst_219_);
goto v___jp_234_;
}
}
else
{
lean_inc(v_col_226_);
lean_inc(v_stop_225_);
lean_dec(v_fst_219_);
goto v___jp_234_;
}
v___jp_234_:
{
uint8_t v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_243_; 
v___x_235_ = 0;
v___x_236_ = lean_unsigned_to_nat(1u);
v___x_237_ = lean_nat_add(v_snd_220_, v___x_236_);
lean_dec(v_snd_220_);
v___x_238_ = lean_string_utf8_next_fast(v_str_231_, v___x_233_);
lean_dec(v___x_233_);
v___x_239_ = lean_nat_sub(v___x_238_, v_startInclusive_232_);
v___x_240_ = lean_nat_add(v_col_226_, v___x_236_);
lean_dec(v_col_226_);
v___x_241_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_241_, 0, v___x_239_);
lean_ctor_set(v___x_241_, 1, v_stop_225_);
lean_ctor_set(v___x_241_, 2, v___x_240_);
lean_ctor_set_uint8(v___x_241_, sizeof(void*)*3, v___x_235_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 1, v___x_237_);
lean_ctor_set(v___x_222_, 0, v___x_241_);
v___x_243_ = v___x_222_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_241_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v___x_237_);
v___x_243_ = v_reuseFailAlloc_245_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
v_a_218_ = v___x_243_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg___boxed(lean_object* v_s_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(v_s_253_, v_a_254_);
lean_dec_ref(v_s_253_);
return v_res_255_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Cursor_isBlank(lean_object* v_s_256_, lean_object* v_c_257_){
_start:
{
lean_object* v_count_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v_fst_261_; lean_object* v_pos_262_; lean_object* v_stop_263_; uint8_t v___x_264_; 
v_count_258_ = lean_unsigned_to_nat(0u);
v___x_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_259_, 0, v_c_257_);
lean_ctor_set(v___x_259_, 1, v_count_258_);
v___x_260_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(v_s_256_, v___x_259_);
v_fst_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_fst_261_);
lean_dec_ref(v___x_260_);
v_pos_262_ = lean_ctor_get(v_fst_261_, 0);
lean_inc(v_pos_262_);
v_stop_263_ = lean_ctor_get(v_fst_261_, 1);
lean_inc(v_stop_263_);
lean_dec(v_fst_261_);
v___x_264_ = lean_nat_dec_le(v_stop_263_, v_pos_262_);
lean_dec(v_pos_262_);
lean_dec(v_stop_263_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_isBlank___boxed(lean_object* v_s_265_, lean_object* v_c_266_){
_start:
{
uint8_t v_res_267_; lean_object* v_r_268_; 
v_res_267_ = l_Lean_Markdown_Cursor_isBlank(v_s_265_, v_c_266_);
lean_dec_ref(v_s_265_);
v_r_268_ = lean_box(v_res_267_);
return v_r_268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0(lean_object* v_s_269_, lean_object* v_inst_270_, lean_object* v_a_271_){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___redArg(v_s_269_, v_a_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0___boxed(lean_object* v_s_273_, lean_object* v_inst_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_Cursor_isBlank_spec__0(v_s_273_, v_inst_274_, v_a_275_);
lean_dec_ref(v_s_273_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_verbatimLine(lean_object* v_s_277_, lean_object* v_c_278_){
_start:
{
lean_object* v_pos_279_; lean_object* v_stop_280_; lean_object* v_col_281_; uint8_t v_partialTab_282_; lean_object* v_pos_284_; 
v_pos_279_ = lean_ctor_get(v_c_278_, 0);
lean_inc(v_pos_279_);
v_stop_280_ = lean_ctor_get(v_c_278_, 1);
lean_inc(v_stop_280_);
v_col_281_ = lean_ctor_get(v_c_278_, 2);
lean_inc(v_col_281_);
v_partialTab_282_ = lean_ctor_get_uint8(v_c_278_, sizeof(void*)*3);
lean_dec_ref(v_c_278_);
if (v_partialTab_282_ == 0)
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
lean_dec(v_col_281_);
v___x_290_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_279_, v_stop_280_);
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_290_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
return v___x_292_;
}
else
{
uint8_t v___x_293_; 
v___x_293_ = lean_nat_dec_lt(v_pos_279_, v_stop_280_);
if (v___x_293_ == 0)
{
v_pos_284_ = v_pos_279_;
goto v___jp_283_;
}
else
{
lean_object* v_str_294_; lean_object* v_startInclusive_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v_str_294_ = lean_ctor_get(v_s_277_, 0);
v_startInclusive_295_ = lean_ctor_get(v_s_277_, 1);
v___x_296_ = lean_nat_add(v_startInclusive_295_, v_pos_279_);
lean_dec(v_pos_279_);
v___x_297_ = lean_string_utf8_next_fast(v_str_294_, v___x_296_);
lean_dec(v___x_296_);
v___x_298_ = lean_nat_sub(v___x_297_, v_startInclusive_295_);
v_pos_284_ = v___x_298_;
goto v___jp_283_;
}
}
v___jp_283_:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_285_ = l_Lean_Markdown_subsliceClamped___redArg(v_pos_284_, v_stop_280_);
v___x_286_ = lean_unsigned_to_nat(4u);
v___x_287_ = lean_nat_mod(v_col_281_, v___x_286_);
lean_dec(v_col_281_);
v___x_288_ = lean_nat_sub(v___x_286_, v___x_287_);
lean_dec(v___x_287_);
v___x_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_285_);
lean_ctor_set(v___x_289_, 1, v___x_288_);
return v___x_289_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Cursor_verbatimLine___boxed(lean_object* v_s_299_, lean_object* v_c_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_Markdown_Cursor_verbatimLine(v_s_299_, v_c_300_);
lean_dec_ref(v_s_299_);
return v_res_301_;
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
