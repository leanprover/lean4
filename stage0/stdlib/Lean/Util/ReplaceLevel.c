// Lean compiler output
// Module: Lean.Util.ReplaceLevel
// Imports: public import Lean.Expr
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_mod(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_sort___override(lean_object*);
uint8_t l_ptrEqList___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Level_replace(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Expr_ReplaceLevelImpl_cacheSize;
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_cache(size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_cache___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_replaceUnsafeM(lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_replaceUnsafeM___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_notAnExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_notAnExpr___closed__0 = (const lean_object*)&l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_notAnExpr___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_notAnExpr = (const lean_object*)&l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_notAnExpr___closed__0_value;
static lean_once_cell_t l_Lean_Expr_ReplaceLevelImpl_initCache___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache___closed__0;
static const lean_string_object l_Lean_Expr_ReplaceLevelImpl_initCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache___closed__1 = (const lean_object*)&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__1_value;
static const lean_ctor_object l_Lean_Expr_ReplaceLevelImpl_initCache___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__1_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache___closed__2 = (const lean_object*)&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__2_value;
static lean_once_cell_t l_Lean_Expr_ReplaceLevelImpl_initCache___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache___closed__3;
static lean_once_cell_t l_Lean_Expr_ReplaceLevelImpl_initCache___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache___closed__4;
static lean_once_cell_t l_Lean_Expr_ReplaceLevelImpl_initCache___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache___closed__5;
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_initCache;
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_replaceLevel(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Level_replace(lean_object* v_f_x3f_1_, lean_object* v_u_2_){
_start:
{
lean_object* v___x_3_; 
lean_inc_ref(v_f_x3f_1_);
lean_inc(v_u_2_);
v___x_3_ = lean_apply_1(v_f_x3f_1_, v_u_2_);
if (lean_obj_tag(v___x_3_) == 0)
{
switch(lean_obj_tag(v_u_2_))
{
case 1:
{
lean_object* v_a_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v_a_4_ = lean_ctor_get(v_u_2_, 0);
lean_inc(v_a_4_);
lean_dec_ref_known(v_u_2_, 1);
v___x_5_ = l_Lean_Level_replace(v_f_x3f_1_, v_a_4_);
v___x_6_ = l_Lean_Level_succ___override(v___x_5_);
return v___x_6_;
}
case 2:
{
lean_object* v_a_7_; lean_object* v_a_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_a_7_ = lean_ctor_get(v_u_2_, 0);
lean_inc(v_a_7_);
v_a_8_ = lean_ctor_get(v_u_2_, 1);
lean_inc(v_a_8_);
lean_dec_ref_known(v_u_2_, 2);
lean_inc_ref(v_f_x3f_1_);
v___x_9_ = l_Lean_Level_replace(v_f_x3f_1_, v_a_7_);
v___x_10_ = l_Lean_Level_replace(v_f_x3f_1_, v_a_8_);
v___x_11_ = l_Lean_mkLevelMax_x27(v___x_9_, v___x_10_);
return v___x_11_;
}
case 3:
{
lean_object* v_a_12_; lean_object* v_a_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v_a_12_ = lean_ctor_get(v_u_2_, 0);
lean_inc(v_a_12_);
v_a_13_ = lean_ctor_get(v_u_2_, 1);
lean_inc(v_a_13_);
lean_dec_ref_known(v_u_2_, 2);
lean_inc_ref(v_f_x3f_1_);
v___x_14_ = l_Lean_Level_replace(v_f_x3f_1_, v_a_12_);
v___x_15_ = l_Lean_Level_replace(v_f_x3f_1_, v_a_13_);
v___x_16_ = l_Lean_mkLevelIMax_x27(v___x_14_, v___x_15_);
return v___x_16_;
}
default: 
{
lean_dec_ref(v_f_x3f_1_);
return v_u_2_;
}
}
}
else
{
lean_object* v_val_17_; 
lean_dec(v_u_2_);
lean_dec_ref(v_f_x3f_1_);
v_val_17_ = lean_ctor_get(v___x_3_, 0);
lean_inc(v_val_17_);
lean_dec_ref_known(v___x_3_, 1);
return v_val_17_;
}
}
}
static size_t _init_l_Lean_Expr_ReplaceLevelImpl_cacheSize(void){
_start:
{
size_t v___x_18_; 
v___x_18_ = ((size_t)8191ULL);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_cache(size_t v_i_19_, lean_object* v_key_20_, lean_object* v_result_21_, lean_object* v_a_22_){
_start:
{
lean_object* v_keys_23_; lean_object* v_results_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_34_; 
v_keys_23_ = lean_ctor_get(v_a_22_, 0);
v_results_24_ = lean_ctor_get(v_a_22_, 1);
v_isSharedCheck_34_ = !lean_is_exclusive(v_a_22_);
if (v_isSharedCheck_34_ == 0)
{
v___x_26_ = v_a_22_;
v_isShared_27_ = v_isSharedCheck_34_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_results_24_);
lean_inc(v_keys_23_);
lean_dec(v_a_22_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_34_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_31_; 
v___x_28_ = lean_array_uset(v_keys_23_, v_i_19_, v_key_20_);
lean_inc_ref(v_result_21_);
v___x_29_ = lean_array_uset(v_results_24_, v_i_19_, v_result_21_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 1, v___x_29_);
lean_ctor_set(v___x_26_, 0, v___x_28_);
v___x_31_ = v___x_26_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_33_; 
v_reuseFailAlloc_33_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_33_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_33_, 1, v___x_29_);
v___x_31_ = v_reuseFailAlloc_33_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
lean_object* v___x_32_; 
v___x_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_32_, 0, v_result_21_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
return v___x_32_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_cache___boxed(lean_object* v_i_35_, lean_object* v_key_36_, lean_object* v_result_37_, lean_object* v_a_38_){
_start:
{
size_t v_i_boxed_39_; lean_object* v_res_40_; 
v_i_boxed_39_ = lean_unbox_usize(v_i_35_);
lean_dec(v_i_35_);
v_res_40_ = l_Lean_Expr_ReplaceLevelImpl_cache(v_i_boxed_39_, v_key_36_, v_result_37_, v_a_38_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit_spec__0(lean_object* v_f_x3f_41_, lean_object* v_a_42_, lean_object* v_a_43_){
_start:
{
if (lean_obj_tag(v_a_42_) == 0)
{
lean_object* v___x_44_; 
lean_dec_ref(v_f_x3f_41_);
v___x_44_ = l_List_reverse___redArg(v_a_43_);
return v___x_44_;
}
else
{
lean_object* v_head_45_; lean_object* v_tail_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_55_; 
v_head_45_ = lean_ctor_get(v_a_42_, 0);
v_tail_46_ = lean_ctor_get(v_a_42_, 1);
v_isSharedCheck_55_ = !lean_is_exclusive(v_a_42_);
if (v_isSharedCheck_55_ == 0)
{
v___x_48_ = v_a_42_;
v_isShared_49_ = v_isSharedCheck_55_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_tail_46_);
lean_inc(v_head_45_);
lean_dec(v_a_42_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_55_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_50_; lean_object* v___x_52_; 
lean_inc_ref(v_f_x3f_41_);
v___x_50_ = l_Lean_Level_replace(v_f_x3f_41_, v_head_45_);
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 1, v_a_43_);
lean_ctor_set(v___x_48_, 0, v___x_50_);
v___x_52_ = v___x_48_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_a_43_);
v___x_52_ = v_reuseFailAlloc_54_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
v_a_42_ = v_tail_46_;
v_a_43_ = v___x_52_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(lean_object* v_f_x3f_56_, size_t v_size_57_, lean_object* v_e_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_keys_60_; lean_object* v_results_61_; size_t v___x_62_; size_t v___x_63_; lean_object* v___x_64_; size_t v___x_65_; uint8_t v___x_66_; 
v_keys_60_ = lean_ctor_get(v_a_59_, 0);
v_results_61_ = lean_ctor_get(v_a_59_, 1);
v___x_62_ = lean_ptr_addr(v_e_58_);
v___x_63_ = lean_usize_mod(v___x_62_, v_size_57_);
v___x_64_ = lean_array_uget_borrowed(v_keys_60_, v___x_63_);
v___x_65_ = lean_ptr_addr(v___x_64_);
v___x_66_ = lean_usize_dec_eq(v___x_65_, v___x_62_);
if (v___x_66_ == 0)
{
switch(lean_obj_tag(v_e_58_))
{
case 3:
{
lean_object* v_u_67_; lean_object* v___x_68_; size_t v___x_69_; size_t v___x_70_; uint8_t v___x_71_; 
v_u_67_ = lean_ctor_get(v_e_58_, 0);
lean_inc(v_u_67_);
v___x_68_ = l_Lean_Level_replace(v_f_x3f_56_, v_u_67_);
v___x_69_ = lean_ptr_addr(v_u_67_);
v___x_70_ = lean_ptr_addr(v___x_68_);
v___x_71_ = lean_usize_dec_eq(v___x_69_, v___x_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = l_Lean_Expr_sort___override(v___x_68_);
v___x_73_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_72_, v_a_59_);
return v___x_73_;
}
else
{
lean_object* v___x_74_; 
lean_dec(v___x_68_);
lean_inc_ref(v_e_58_);
v___x_74_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_a_59_);
return v___x_74_;
}
}
case 4:
{
lean_object* v_declName_75_; lean_object* v_us_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; 
v_declName_75_ = lean_ctor_get(v_e_58_, 0);
v_us_76_ = lean_ctor_get(v_e_58_, 1);
v___x_77_ = lean_box(0);
lean_inc(v_us_76_);
v___x_78_ = l_List_mapTR_loop___at___00__private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit_spec__0(v_f_x3f_56_, v_us_76_, v___x_77_);
v___x_79_ = l_ptrEqList___redArg(v_us_76_, v___x_78_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; lean_object* v___x_81_; 
lean_inc(v_declName_75_);
v___x_80_ = l_Lean_Expr_const___override(v_declName_75_, v___x_78_);
v___x_81_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_80_, v_a_59_);
return v___x_81_;
}
else
{
lean_object* v___x_82_; 
lean_dec(v___x_78_);
lean_inc_ref(v_e_58_);
v___x_82_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_a_59_);
return v___x_82_;
}
}
case 5:
{
lean_object* v_fn_83_; lean_object* v_arg_84_; lean_object* v___x_85_; lean_object* v_fst_86_; lean_object* v_snd_87_; lean_object* v___x_88_; lean_object* v_fst_89_; lean_object* v_snd_90_; size_t v___x_91_; size_t v___x_92_; uint8_t v___x_93_; 
v_fn_83_ = lean_ctor_get(v_e_58_, 0);
v_arg_84_ = lean_ctor_get(v_e_58_, 1);
lean_inc_ref(v_fn_83_);
lean_inc_ref(v_f_x3f_56_);
v___x_85_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_fn_83_, v_a_59_);
v_fst_86_ = lean_ctor_get(v___x_85_, 0);
lean_inc(v_fst_86_);
v_snd_87_ = lean_ctor_get(v___x_85_, 1);
lean_inc(v_snd_87_);
lean_dec_ref(v___x_85_);
lean_inc_ref(v_arg_84_);
v___x_88_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_arg_84_, v_snd_87_);
v_fst_89_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_fst_89_);
v_snd_90_ = lean_ctor_get(v___x_88_, 1);
lean_inc(v_snd_90_);
lean_dec_ref(v___x_88_);
v___x_91_ = lean_ptr_addr(v_fn_83_);
v___x_92_ = lean_ptr_addr(v_fst_86_);
v___x_93_ = lean_usize_dec_eq(v___x_91_, v___x_92_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = l_Lean_Expr_app___override(v_fst_86_, v_fst_89_);
v___x_95_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_94_, v_snd_90_);
return v___x_95_;
}
else
{
size_t v___x_96_; size_t v___x_97_; uint8_t v___x_98_; 
v___x_96_ = lean_ptr_addr(v_arg_84_);
v___x_97_ = lean_ptr_addr(v_fst_89_);
v___x_98_ = lean_usize_dec_eq(v___x_96_, v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = l_Lean_Expr_app___override(v_fst_86_, v_fst_89_);
v___x_100_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_99_, v_snd_90_);
return v___x_100_;
}
else
{
lean_object* v___x_101_; 
lean_dec(v_fst_89_);
lean_dec(v_fst_86_);
lean_inc_ref(v_e_58_);
v___x_101_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_snd_90_);
return v___x_101_;
}
}
}
case 6:
{
lean_object* v_binderName_102_; lean_object* v_binderType_103_; lean_object* v_body_104_; uint8_t v_binderInfo_105_; lean_object* v___x_106_; lean_object* v_fst_107_; lean_object* v_snd_108_; lean_object* v___x_109_; lean_object* v_fst_110_; lean_object* v_snd_111_; size_t v___x_112_; size_t v___x_113_; uint8_t v___x_114_; 
v_binderName_102_ = lean_ctor_get(v_e_58_, 0);
v_binderType_103_ = lean_ctor_get(v_e_58_, 1);
v_body_104_ = lean_ctor_get(v_e_58_, 2);
v_binderInfo_105_ = lean_ctor_get_uint8(v_e_58_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_103_);
lean_inc_ref(v_f_x3f_56_);
v___x_106_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_binderType_103_, v_a_59_);
v_fst_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc(v_fst_107_);
v_snd_108_ = lean_ctor_get(v___x_106_, 1);
lean_inc(v_snd_108_);
lean_dec_ref(v___x_106_);
lean_inc_ref(v_body_104_);
v___x_109_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_body_104_, v_snd_108_);
v_fst_110_ = lean_ctor_get(v___x_109_, 0);
lean_inc(v_fst_110_);
v_snd_111_ = lean_ctor_get(v___x_109_, 1);
lean_inc(v_snd_111_);
lean_dec_ref(v___x_109_);
v___x_112_ = lean_ptr_addr(v_binderType_103_);
v___x_113_ = lean_ptr_addr(v_fst_107_);
v___x_114_ = lean_usize_dec_eq(v___x_112_, v___x_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; lean_object* v___x_116_; 
lean_inc(v_binderName_102_);
v___x_115_ = l_Lean_Expr_lam___override(v_binderName_102_, v_fst_107_, v_fst_110_, v_binderInfo_105_);
v___x_116_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_115_, v_snd_111_);
return v___x_116_;
}
else
{
size_t v___x_117_; size_t v___x_118_; uint8_t v___x_119_; 
v___x_117_ = lean_ptr_addr(v_body_104_);
v___x_118_ = lean_ptr_addr(v_fst_110_);
v___x_119_ = lean_usize_dec_eq(v___x_117_, v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; lean_object* v___x_121_; 
lean_inc(v_binderName_102_);
v___x_120_ = l_Lean_Expr_lam___override(v_binderName_102_, v_fst_107_, v_fst_110_, v_binderInfo_105_);
v___x_121_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_120_, v_snd_111_);
return v___x_121_;
}
else
{
uint8_t v___x_122_; 
v___x_122_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_105_, v_binderInfo_105_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; 
lean_inc(v_binderName_102_);
v___x_123_ = l_Lean_Expr_lam___override(v_binderName_102_, v_fst_107_, v_fst_110_, v_binderInfo_105_);
v___x_124_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_123_, v_snd_111_);
return v___x_124_;
}
else
{
lean_object* v___x_125_; 
lean_dec(v_fst_110_);
lean_dec(v_fst_107_);
lean_inc_ref(v_e_58_);
v___x_125_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_snd_111_);
return v___x_125_;
}
}
}
}
case 7:
{
lean_object* v_binderName_126_; lean_object* v_binderType_127_; lean_object* v_body_128_; uint8_t v_binderInfo_129_; lean_object* v___x_130_; lean_object* v_fst_131_; lean_object* v_snd_132_; lean_object* v___x_133_; lean_object* v_fst_134_; lean_object* v_snd_135_; size_t v___x_136_; size_t v___x_137_; uint8_t v___x_138_; 
v_binderName_126_ = lean_ctor_get(v_e_58_, 0);
v_binderType_127_ = lean_ctor_get(v_e_58_, 1);
v_body_128_ = lean_ctor_get(v_e_58_, 2);
v_binderInfo_129_ = lean_ctor_get_uint8(v_e_58_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_127_);
lean_inc_ref(v_f_x3f_56_);
v___x_130_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_binderType_127_, v_a_59_);
v_fst_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc(v_fst_131_);
v_snd_132_ = lean_ctor_get(v___x_130_, 1);
lean_inc(v_snd_132_);
lean_dec_ref(v___x_130_);
lean_inc_ref(v_body_128_);
v___x_133_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_body_128_, v_snd_132_);
v_fst_134_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_fst_134_);
v_snd_135_ = lean_ctor_get(v___x_133_, 1);
lean_inc(v_snd_135_);
lean_dec_ref(v___x_133_);
v___x_136_ = lean_ptr_addr(v_binderType_127_);
v___x_137_ = lean_ptr_addr(v_fst_131_);
v___x_138_ = lean_usize_dec_eq(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; 
lean_inc(v_binderName_126_);
v___x_139_ = l_Lean_Expr_forallE___override(v_binderName_126_, v_fst_131_, v_fst_134_, v_binderInfo_129_);
v___x_140_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_139_, v_snd_135_);
return v___x_140_;
}
else
{
size_t v___x_141_; size_t v___x_142_; uint8_t v___x_143_; 
v___x_141_ = lean_ptr_addr(v_body_128_);
v___x_142_ = lean_ptr_addr(v_fst_134_);
v___x_143_ = lean_usize_dec_eq(v___x_141_, v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; 
lean_inc(v_binderName_126_);
v___x_144_ = l_Lean_Expr_forallE___override(v_binderName_126_, v_fst_131_, v_fst_134_, v_binderInfo_129_);
v___x_145_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_144_, v_snd_135_);
return v___x_145_;
}
else
{
uint8_t v___x_146_; 
v___x_146_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_129_, v_binderInfo_129_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; 
lean_inc(v_binderName_126_);
v___x_147_ = l_Lean_Expr_forallE___override(v_binderName_126_, v_fst_131_, v_fst_134_, v_binderInfo_129_);
v___x_148_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_147_, v_snd_135_);
return v___x_148_;
}
else
{
lean_object* v___x_149_; 
lean_dec(v_fst_134_);
lean_dec(v_fst_131_);
lean_inc_ref(v_e_58_);
v___x_149_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_snd_135_);
return v___x_149_;
}
}
}
}
case 8:
{
lean_object* v_declName_150_; lean_object* v_type_151_; lean_object* v_value_152_; lean_object* v_body_153_; uint8_t v_nondep_154_; lean_object* v___x_155_; lean_object* v_fst_156_; lean_object* v_snd_157_; lean_object* v___x_158_; lean_object* v_fst_159_; lean_object* v_snd_160_; lean_object* v___x_161_; lean_object* v_fst_162_; lean_object* v_snd_163_; size_t v___x_164_; size_t v___x_165_; uint8_t v___x_166_; 
v_declName_150_ = lean_ctor_get(v_e_58_, 0);
v_type_151_ = lean_ctor_get(v_e_58_, 1);
v_value_152_ = lean_ctor_get(v_e_58_, 2);
v_body_153_ = lean_ctor_get(v_e_58_, 3);
v_nondep_154_ = lean_ctor_get_uint8(v_e_58_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_151_);
lean_inc_ref_n(v_f_x3f_56_, 2);
v___x_155_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_type_151_, v_a_59_);
v_fst_156_ = lean_ctor_get(v___x_155_, 0);
lean_inc(v_fst_156_);
v_snd_157_ = lean_ctor_get(v___x_155_, 1);
lean_inc(v_snd_157_);
lean_dec_ref(v___x_155_);
lean_inc_ref(v_value_152_);
v___x_158_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_value_152_, v_snd_157_);
v_fst_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc(v_fst_159_);
v_snd_160_ = lean_ctor_get(v___x_158_, 1);
lean_inc(v_snd_160_);
lean_dec_ref(v___x_158_);
lean_inc_ref(v_body_153_);
v___x_161_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_body_153_, v_snd_160_);
v_fst_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_fst_162_);
v_snd_163_ = lean_ctor_get(v___x_161_, 1);
lean_inc(v_snd_163_);
lean_dec_ref(v___x_161_);
v___x_164_ = lean_ptr_addr(v_type_151_);
v___x_165_ = lean_ptr_addr(v_fst_156_);
v___x_166_ = lean_usize_dec_eq(v___x_164_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; 
lean_inc(v_declName_150_);
v___x_167_ = l_Lean_Expr_letE___override(v_declName_150_, v_fst_156_, v_fst_159_, v_fst_162_, v_nondep_154_);
v___x_168_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_167_, v_snd_163_);
return v___x_168_;
}
else
{
size_t v___x_169_; size_t v___x_170_; uint8_t v___x_171_; 
v___x_169_ = lean_ptr_addr(v_value_152_);
v___x_170_ = lean_ptr_addr(v_fst_159_);
v___x_171_ = lean_usize_dec_eq(v___x_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; 
lean_inc(v_declName_150_);
v___x_172_ = l_Lean_Expr_letE___override(v_declName_150_, v_fst_156_, v_fst_159_, v_fst_162_, v_nondep_154_);
v___x_173_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_172_, v_snd_163_);
return v___x_173_;
}
else
{
size_t v___x_174_; size_t v___x_175_; uint8_t v___x_176_; 
v___x_174_ = lean_ptr_addr(v_body_153_);
v___x_175_ = lean_ptr_addr(v_fst_162_);
v___x_176_ = lean_usize_dec_eq(v___x_174_, v___x_175_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; lean_object* v___x_178_; 
lean_inc(v_declName_150_);
v___x_177_ = l_Lean_Expr_letE___override(v_declName_150_, v_fst_156_, v_fst_159_, v_fst_162_, v_nondep_154_);
v___x_178_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_177_, v_snd_163_);
return v___x_178_;
}
else
{
lean_object* v___x_179_; 
lean_dec(v_fst_162_);
lean_dec(v_fst_159_);
lean_dec(v_fst_156_);
lean_inc_ref(v_e_58_);
v___x_179_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_snd_163_);
return v___x_179_;
}
}
}
}
case 10:
{
lean_object* v_data_180_; lean_object* v_expr_181_; lean_object* v___x_182_; lean_object* v_fst_183_; lean_object* v_snd_184_; size_t v___x_185_; size_t v___x_186_; uint8_t v___x_187_; 
v_data_180_ = lean_ctor_get(v_e_58_, 0);
v_expr_181_ = lean_ctor_get(v_e_58_, 1);
lean_inc_ref(v_expr_181_);
v___x_182_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_expr_181_, v_a_59_);
v_fst_183_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_fst_183_);
v_snd_184_ = lean_ctor_get(v___x_182_, 1);
lean_inc(v_snd_184_);
lean_dec_ref(v___x_182_);
v___x_185_ = lean_ptr_addr(v_expr_181_);
v___x_186_ = lean_ptr_addr(v_fst_183_);
v___x_187_ = lean_usize_dec_eq(v___x_185_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; lean_object* v___x_189_; 
lean_inc(v_data_180_);
v___x_188_ = l_Lean_Expr_mdata___override(v_data_180_, v_fst_183_);
v___x_189_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_188_, v_snd_184_);
return v___x_189_;
}
else
{
lean_object* v___x_190_; 
lean_dec(v_fst_183_);
lean_inc_ref(v_e_58_);
v___x_190_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_snd_184_);
return v___x_190_;
}
}
case 11:
{
lean_object* v_typeName_191_; lean_object* v_idx_192_; lean_object* v_struct_193_; lean_object* v___x_194_; lean_object* v_fst_195_; lean_object* v_snd_196_; size_t v___x_197_; size_t v___x_198_; uint8_t v___x_199_; 
v_typeName_191_ = lean_ctor_get(v_e_58_, 0);
v_idx_192_ = lean_ctor_get(v_e_58_, 1);
v_struct_193_ = lean_ctor_get(v_e_58_, 2);
lean_inc_ref(v_struct_193_);
v___x_194_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_56_, v_size_57_, v_struct_193_, v_a_59_);
v_fst_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_fst_195_);
v_snd_196_ = lean_ctor_get(v___x_194_, 1);
lean_inc(v_snd_196_);
lean_dec_ref(v___x_194_);
v___x_197_ = lean_ptr_addr(v_struct_193_);
v___x_198_ = lean_ptr_addr(v_fst_195_);
v___x_199_ = lean_usize_dec_eq(v___x_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; 
lean_inc(v_idx_192_);
lean_inc(v_typeName_191_);
v___x_200_ = l_Lean_Expr_proj___override(v_typeName_191_, v_idx_192_, v_fst_195_);
v___x_201_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v___x_200_, v_snd_196_);
return v___x_201_;
}
else
{
lean_object* v___x_202_; 
lean_dec(v_fst_195_);
lean_inc_ref(v_e_58_);
v___x_202_ = l_Lean_Expr_ReplaceLevelImpl_cache(v___x_63_, v_e_58_, v_e_58_, v_snd_196_);
return v___x_202_;
}
}
default: 
{
lean_object* v___x_203_; 
lean_dec_ref(v_f_x3f_56_);
v___x_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_203_, 0, v_e_58_);
lean_ctor_set(v___x_203_, 1, v_a_59_);
return v___x_203_;
}
}
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; 
lean_dec_ref(v_e_58_);
lean_dec_ref(v_f_x3f_56_);
v___x_204_ = lean_array_uget(v_results_61_, v___x_63_);
v___x_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v_a_59_);
return v___x_205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit___boxed(lean_object* v_f_x3f_206_, lean_object* v_size_207_, lean_object* v_e_208_, lean_object* v_a_209_){
_start:
{
size_t v_size_boxed_210_; lean_object* v_res_211_; 
v_size_boxed_210_ = lean_unbox_usize(v_size_207_);
lean_dec(v_size_207_);
v_res_211_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_206_, v_size_boxed_210_, v_e_208_, v_a_209_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_replaceUnsafeM(lean_object* v_f_x3f_212_, size_t v_size_213_, lean_object* v_e_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_212_, v_size_213_, v_e_214_, v_a_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_replaceUnsafeM___boxed(lean_object* v_f_x3f_217_, lean_object* v_size_218_, lean_object* v_e_219_, lean_object* v_a_220_){
_start:
{
size_t v_size_boxed_221_; lean_object* v_res_222_; 
v_size_boxed_221_ = lean_unbox_usize(v_size_218_);
lean_dec(v_size_218_);
v_res_222_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafeM(v_f_x3f_217_, v_size_boxed_221_, v_e_219_, v_a_220_);
return v_res_222_;
}
}
static lean_object* _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__0(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = ((lean_object*)(l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_notAnExpr));
v___x_227_ = lean_unsigned_to_nat(8191u);
v___x_228_ = lean_mk_array(v___x_227_, v___x_226_);
return v___x_228_;
}
}
static lean_object* _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__3(void){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_232_ = lean_box(0);
v___x_233_ = ((lean_object*)(l_Lean_Expr_ReplaceLevelImpl_initCache___closed__2));
v___x_234_ = l_Lean_Expr_const___override(v___x_233_, v___x_232_);
return v___x_234_;
}
}
static lean_object* _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__4(void){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_235_ = lean_obj_once(&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__3, &l_Lean_Expr_ReplaceLevelImpl_initCache___closed__3_once, _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__3);
v___x_236_ = lean_unsigned_to_nat(8191u);
v___x_237_ = lean_mk_array(v___x_236_, v___x_235_);
return v___x_237_;
}
}
static lean_object* _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__5(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_238_ = lean_obj_once(&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__4, &l_Lean_Expr_ReplaceLevelImpl_initCache___closed__4_once, _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__4);
v___x_239_ = lean_obj_once(&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__0, &l_Lean_Expr_ReplaceLevelImpl_initCache___closed__0_once, _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__0);
v___x_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
lean_ctor_set(v___x_240_, 1, v___x_238_);
return v___x_240_;
}
}
static lean_object* _init_l_Lean_Expr_ReplaceLevelImpl_initCache(void){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_obj_once(&l_Lean_Expr_ReplaceLevelImpl_initCache___closed__5, &l_Lean_Expr_ReplaceLevelImpl_initCache___closed__5_once, _init_l_Lean_Expr_ReplaceLevelImpl_initCache___closed__5);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(lean_object* v_f_x3f_242_, lean_object* v_e_243_){
_start:
{
size_t v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v_fst_247_; 
v___x_244_ = ((size_t)8191ULL);
v___x_245_ = l_Lean_Expr_ReplaceLevelImpl_initCache;
v___x_246_ = l___private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit(v_f_x3f_242_, v___x_244_, v_e_243_, v___x_245_);
v_fst_247_ = lean_ctor_get(v___x_246_, 0);
lean_inc(v_fst_247_);
lean_dec_ref(v___x_246_);
return v_fst_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_replaceLevel(lean_object* v_f_x3f_248_, lean_object* v_x_249_){
_start:
{
switch(lean_obj_tag(v_x_249_))
{
case 3:
{
lean_object* v_u_250_; lean_object* v___x_251_; size_t v___x_252_; size_t v___x_253_; uint8_t v___x_254_; 
v_u_250_ = lean_ctor_get(v_x_249_, 0);
lean_inc(v_u_250_);
v___x_251_ = l_Lean_Level_replace(v_f_x3f_248_, v_u_250_);
v___x_252_ = lean_ptr_addr(v_u_250_);
v___x_253_ = lean_ptr_addr(v___x_251_);
v___x_254_ = lean_usize_dec_eq(v___x_252_, v___x_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; 
lean_dec_ref_known(v_x_249_, 1);
v___x_255_ = l_Lean_Expr_sort___override(v___x_251_);
return v___x_255_;
}
else
{
lean_dec(v___x_251_);
return v_x_249_;
}
}
case 4:
{
lean_object* v_declName_256_; lean_object* v_us_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v_declName_256_ = lean_ctor_get(v_x_249_, 0);
v_us_257_ = lean_ctor_get(v_x_249_, 1);
v___x_258_ = lean_box(0);
lean_inc(v_us_257_);
v___x_259_ = l_List_mapTR_loop___at___00__private_Lean_Util_ReplaceLevel_0__Lean_Expr_ReplaceLevelImpl_replaceUnsafeM_visit_spec__0(v_f_x3f_248_, v_us_257_, v___x_258_);
v___x_260_ = l_ptrEqList___redArg(v_us_257_, v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
lean_inc(v_declName_256_);
lean_dec_ref_known(v_x_249_, 2);
v___x_261_ = l_Lean_Expr_const___override(v_declName_256_, v___x_259_);
return v___x_261_;
}
else
{
lean_dec(v___x_259_);
return v_x_249_;
}
}
case 5:
{
lean_object* v_fn_262_; lean_object* v_arg_263_; lean_object* v_f_264_; lean_object* v_a_265_; size_t v___x_266_; size_t v___x_267_; uint8_t v___x_268_; 
v_fn_262_ = lean_ctor_get(v_x_249_, 0);
v_arg_263_ = lean_ctor_get(v_x_249_, 1);
lean_inc_ref(v_fn_262_);
lean_inc_ref(v_f_x3f_248_);
v_f_264_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_fn_262_);
lean_inc_ref(v_arg_263_);
v_a_265_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_arg_263_);
v___x_266_ = lean_ptr_addr(v_fn_262_);
v___x_267_ = lean_ptr_addr(v_f_264_);
v___x_268_ = lean_usize_dec_eq(v___x_266_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
lean_dec_ref_known(v_x_249_, 2);
v___x_269_ = l_Lean_Expr_app___override(v_f_264_, v_a_265_);
return v___x_269_;
}
else
{
size_t v___x_270_; size_t v___x_271_; uint8_t v___x_272_; 
v___x_270_ = lean_ptr_addr(v_arg_263_);
v___x_271_ = lean_ptr_addr(v_a_265_);
v___x_272_ = lean_usize_dec_eq(v___x_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; 
lean_dec_ref_known(v_x_249_, 2);
v___x_273_ = l_Lean_Expr_app___override(v_f_264_, v_a_265_);
return v___x_273_;
}
else
{
lean_dec_ref(v_a_265_);
lean_dec_ref(v_f_264_);
return v_x_249_;
}
}
}
case 6:
{
lean_object* v_binderName_274_; lean_object* v_binderType_275_; lean_object* v_body_276_; uint8_t v_binderInfo_277_; lean_object* v_d_278_; lean_object* v_b_279_; size_t v___x_280_; size_t v___x_281_; uint8_t v___x_282_; 
v_binderName_274_ = lean_ctor_get(v_x_249_, 0);
v_binderType_275_ = lean_ctor_get(v_x_249_, 1);
v_body_276_ = lean_ctor_get(v_x_249_, 2);
v_binderInfo_277_ = lean_ctor_get_uint8(v_x_249_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_275_);
lean_inc_ref(v_f_x3f_248_);
v_d_278_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_binderType_275_);
lean_inc_ref(v_body_276_);
v_b_279_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_body_276_);
v___x_280_ = lean_ptr_addr(v_binderType_275_);
v___x_281_ = lean_ptr_addr(v_d_278_);
v___x_282_ = lean_usize_dec_eq(v___x_280_, v___x_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; 
lean_inc(v_binderName_274_);
lean_dec_ref_known(v_x_249_, 3);
v___x_283_ = l_Lean_Expr_lam___override(v_binderName_274_, v_d_278_, v_b_279_, v_binderInfo_277_);
return v___x_283_;
}
else
{
size_t v___x_284_; size_t v___x_285_; uint8_t v___x_286_; 
v___x_284_ = lean_ptr_addr(v_body_276_);
v___x_285_ = lean_ptr_addr(v_b_279_);
v___x_286_ = lean_usize_dec_eq(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; 
lean_inc(v_binderName_274_);
lean_dec_ref_known(v_x_249_, 3);
v___x_287_ = l_Lean_Expr_lam___override(v_binderName_274_, v_d_278_, v_b_279_, v_binderInfo_277_);
return v___x_287_;
}
else
{
uint8_t v___x_288_; 
v___x_288_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_277_, v_binderInfo_277_);
if (v___x_288_ == 0)
{
lean_object* v___x_289_; 
lean_inc(v_binderName_274_);
lean_dec_ref_known(v_x_249_, 3);
v___x_289_ = l_Lean_Expr_lam___override(v_binderName_274_, v_d_278_, v_b_279_, v_binderInfo_277_);
return v___x_289_;
}
else
{
lean_dec_ref(v_b_279_);
lean_dec_ref(v_d_278_);
return v_x_249_;
}
}
}
}
case 7:
{
lean_object* v_binderName_290_; lean_object* v_binderType_291_; lean_object* v_body_292_; uint8_t v_binderInfo_293_; lean_object* v_d_294_; lean_object* v_b_295_; size_t v___x_296_; size_t v___x_297_; uint8_t v___x_298_; 
v_binderName_290_ = lean_ctor_get(v_x_249_, 0);
v_binderType_291_ = lean_ctor_get(v_x_249_, 1);
v_body_292_ = lean_ctor_get(v_x_249_, 2);
v_binderInfo_293_ = lean_ctor_get_uint8(v_x_249_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_291_);
lean_inc_ref(v_f_x3f_248_);
v_d_294_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_binderType_291_);
lean_inc_ref(v_body_292_);
v_b_295_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_body_292_);
v___x_296_ = lean_ptr_addr(v_binderType_291_);
v___x_297_ = lean_ptr_addr(v_d_294_);
v___x_298_ = lean_usize_dec_eq(v___x_296_, v___x_297_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; 
lean_inc(v_binderName_290_);
lean_dec_ref_known(v_x_249_, 3);
v___x_299_ = l_Lean_Expr_forallE___override(v_binderName_290_, v_d_294_, v_b_295_, v_binderInfo_293_);
return v___x_299_;
}
else
{
size_t v___x_300_; size_t v___x_301_; uint8_t v___x_302_; 
v___x_300_ = lean_ptr_addr(v_body_292_);
v___x_301_ = lean_ptr_addr(v_b_295_);
v___x_302_ = lean_usize_dec_eq(v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; 
lean_inc(v_binderName_290_);
lean_dec_ref_known(v_x_249_, 3);
v___x_303_ = l_Lean_Expr_forallE___override(v_binderName_290_, v_d_294_, v_b_295_, v_binderInfo_293_);
return v___x_303_;
}
else
{
uint8_t v___x_304_; 
v___x_304_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_293_, v_binderInfo_293_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
lean_inc(v_binderName_290_);
lean_dec_ref_known(v_x_249_, 3);
v___x_305_ = l_Lean_Expr_forallE___override(v_binderName_290_, v_d_294_, v_b_295_, v_binderInfo_293_);
return v___x_305_;
}
else
{
lean_dec_ref(v_b_295_);
lean_dec_ref(v_d_294_);
return v_x_249_;
}
}
}
}
case 8:
{
lean_object* v_declName_306_; lean_object* v_type_307_; lean_object* v_value_308_; lean_object* v_body_309_; uint8_t v_nondep_310_; lean_object* v_t_311_; lean_object* v_v_312_; lean_object* v_b_313_; size_t v___x_314_; size_t v___x_315_; uint8_t v___x_316_; 
v_declName_306_ = lean_ctor_get(v_x_249_, 0);
v_type_307_ = lean_ctor_get(v_x_249_, 1);
v_value_308_ = lean_ctor_get(v_x_249_, 2);
v_body_309_ = lean_ctor_get(v_x_249_, 3);
v_nondep_310_ = lean_ctor_get_uint8(v_x_249_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_307_);
lean_inc_ref_n(v_f_x3f_248_, 2);
v_t_311_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_type_307_);
lean_inc_ref(v_value_308_);
v_v_312_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_value_308_);
lean_inc_ref(v_body_309_);
v_b_313_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_body_309_);
v___x_314_ = lean_ptr_addr(v_type_307_);
v___x_315_ = lean_ptr_addr(v_t_311_);
v___x_316_ = lean_usize_dec_eq(v___x_314_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; 
lean_inc(v_declName_306_);
lean_dec_ref_known(v_x_249_, 4);
v___x_317_ = l_Lean_Expr_letE___override(v_declName_306_, v_t_311_, v_v_312_, v_b_313_, v_nondep_310_);
return v___x_317_;
}
else
{
size_t v___x_318_; size_t v___x_319_; uint8_t v___x_320_; 
v___x_318_ = lean_ptr_addr(v_value_308_);
v___x_319_ = lean_ptr_addr(v_v_312_);
v___x_320_ = lean_usize_dec_eq(v___x_318_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; 
lean_inc(v_declName_306_);
lean_dec_ref_known(v_x_249_, 4);
v___x_321_ = l_Lean_Expr_letE___override(v_declName_306_, v_t_311_, v_v_312_, v_b_313_, v_nondep_310_);
return v___x_321_;
}
else
{
size_t v___x_322_; size_t v___x_323_; uint8_t v___x_324_; 
v___x_322_ = lean_ptr_addr(v_body_309_);
v___x_323_ = lean_ptr_addr(v_b_313_);
v___x_324_ = lean_usize_dec_eq(v___x_322_, v___x_323_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; 
lean_inc(v_declName_306_);
lean_dec_ref_known(v_x_249_, 4);
v___x_325_ = l_Lean_Expr_letE___override(v_declName_306_, v_t_311_, v_v_312_, v_b_313_, v_nondep_310_);
return v___x_325_;
}
else
{
lean_dec_ref(v_b_313_);
lean_dec_ref(v_v_312_);
lean_dec_ref(v_t_311_);
return v_x_249_;
}
}
}
}
case 10:
{
lean_object* v_data_326_; lean_object* v_expr_327_; lean_object* v_b_328_; size_t v___x_329_; size_t v___x_330_; uint8_t v___x_331_; 
v_data_326_ = lean_ctor_get(v_x_249_, 0);
v_expr_327_ = lean_ctor_get(v_x_249_, 1);
lean_inc_ref(v_expr_327_);
v_b_328_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_expr_327_);
v___x_329_ = lean_ptr_addr(v_expr_327_);
v___x_330_ = lean_ptr_addr(v_b_328_);
v___x_331_ = lean_usize_dec_eq(v___x_329_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
lean_inc(v_data_326_);
lean_dec_ref_known(v_x_249_, 2);
v___x_332_ = l_Lean_Expr_mdata___override(v_data_326_, v_b_328_);
return v___x_332_;
}
else
{
lean_dec_ref(v_b_328_);
return v_x_249_;
}
}
case 11:
{
lean_object* v_typeName_333_; lean_object* v_idx_334_; lean_object* v_struct_335_; lean_object* v_b_336_; size_t v___x_337_; size_t v___x_338_; uint8_t v___x_339_; 
v_typeName_333_ = lean_ctor_get(v_x_249_, 0);
v_idx_334_ = lean_ctor_get(v_x_249_, 1);
v_struct_335_ = lean_ctor_get(v_x_249_, 2);
lean_inc_ref(v_struct_335_);
v_b_336_ = l_Lean_Expr_ReplaceLevelImpl_replaceUnsafe(v_f_x3f_248_, v_struct_335_);
v___x_337_ = lean_ptr_addr(v_struct_335_);
v___x_338_ = lean_ptr_addr(v_b_336_);
v___x_339_ = lean_usize_dec_eq(v___x_337_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; 
lean_inc(v_idx_334_);
lean_inc(v_typeName_333_);
lean_dec_ref_known(v_x_249_, 3);
v___x_340_ = l_Lean_Expr_proj___override(v_typeName_333_, v_idx_334_, v_b_336_);
return v___x_340_;
}
else
{
lean_dec_ref(v_b_336_);
return v_x_249_;
}
}
default: 
{
lean_dec_ref(v_f_x3f_248_);
return v_x_249_;
}
}
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_ReplaceLevel(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Expr_ReplaceLevelImpl_cacheSize = _init_l_Lean_Expr_ReplaceLevelImpl_cacheSize();
l_Lean_Expr_ReplaceLevelImpl_initCache = _init_l_Lean_Expr_ReplaceLevelImpl_initCache();
lean_mark_persistent(l_Lean_Expr_ReplaceLevelImpl_initCache);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_ReplaceLevel(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_ReplaceLevel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ReplaceLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_ReplaceLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_ReplaceLevel(builtin);
}
#ifdef __cplusplus
}
#endif
