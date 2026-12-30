// Lean compiler output
// Module: Lean.Meta.HasAssignableMVar
// Imports: public import Lean.Meta.Basic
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
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_MetavarContext_getLevelDecl(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getDecl(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_hasAssignableLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_hasAssignableLevelMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "hasAssignableMVar"};
static const lean_object* l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_hasAssignableMVar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_hasAssignableMVar___closed__0;
static lean_once_cell_t l_Lean_Meta_hasAssignableMVar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_hasAssignableMVar___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_hasAssignableMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_hasAssignableMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg(lean_object* v_mvarId_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_mctx_5_; lean_object* v_levelAssignDepth_6_; lean_object* v_decl_7_; lean_object* v_depth_8_; uint8_t v___x_9_; uint8_t v_tag_10_; lean_object* v___x_11_; 
v___x_4_ = lean_st_ref_get(v___y_2_);
v_mctx_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_mctx_5_);
lean_dec(v___x_4_);
v_levelAssignDepth_6_ = lean_ctor_get(v_mctx_5_, 1);
lean_inc(v_levelAssignDepth_6_);
v_decl_7_ = l_Lean_MetavarContext_getLevelDecl(v_mctx_5_, v_mvarId_1_);
lean_dec_ref(v_mctx_5_);
v_depth_8_ = lean_ctor_get(v_decl_7_, 0);
lean_inc(v_depth_8_);
lean_dec_ref(v_decl_7_);
v___x_9_ = lean_nat_dec_le(v_levelAssignDepth_6_, v_depth_8_);
lean_dec(v_depth_8_);
lean_dec(v_levelAssignDepth_6_);
v_tag_10_ = 0;
v___x_11_ = lean_box(v___x_9_);
struct lean_results_1 _res = {v___x_11_, v_tag_10_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v___y_13_, lean_object* v___y_14_){
_start:
{
lean_object* v_res_15_; 
{
struct lean_results_1 _res = l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg(v_mvarId_12_, v___y_13_);
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
lean_dec(v___y_13_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0(lean_object* v_mvarId_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_){
_start:
{
return l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg(v_mvarId_16_, v___y_18_);
}
}
LEAN_EXPORT lean_object* l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___boxed(lean_object* v_mvarId_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0(v_mvarId_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_);
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
return v_res_30_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_hasAssignableLevelMVar(lean_object* v_x_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v___y_38_; lean_object* v___y_39_; lean_object* v___y_40_; lean_object* v___y_41_; lean_object* v___y_42_; lean_object* v_lvl_u2081_49_; lean_object* v_lvl_u2082_50_; lean_object* v___y_51_; lean_object* v___y_52_; lean_object* v___y_53_; lean_object* v___y_54_; 
switch(lean_obj_tag(v_x_31_))
{
case 1:
{
lean_object* v_a_59_; uint8_t v___x_60_; 
v_a_59_ = lean_ctor_get(v_x_31_, 0);
lean_inc(v_a_59_);
lean_dec_ref_known(v_x_31_, 1);
v___x_60_ = l_Lean_Level_hasMVar(v_a_59_);
if (v___x_60_ == 0)
{
uint8_t v_tag_61_; lean_object* v___x_62_; 
lean_dec(v_a_59_);
v_tag_61_ = 0;
v___x_62_ = lean_box(v___x_60_);
struct lean_results_1 _res = {v___x_62_, v_tag_61_};
return _res;
}
else
{
v_x_31_ = v_a_59_;
goto _start;
}
}
case 2:
{
lean_object* v_a_65_; lean_object* v_a_66_; 
v_a_65_ = lean_ctor_get(v_x_31_, 0);
lean_inc(v_a_65_);
v_a_66_ = lean_ctor_get(v_x_31_, 1);
lean_inc(v_a_66_);
lean_dec_ref_known(v_x_31_, 2);
v_lvl_u2081_49_ = v_a_65_;
v_lvl_u2082_50_ = v_a_66_;
v___y_51_ = v_a_32_;
v___y_52_ = v_a_33_;
v___y_53_ = v_a_34_;
v___y_54_ = v_a_35_;
goto v___jp_48_;
}
case 3:
{
lean_object* v_a_67_; lean_object* v_a_68_; 
v_a_67_ = lean_ctor_get(v_x_31_, 0);
lean_inc(v_a_67_);
v_a_68_ = lean_ctor_get(v_x_31_, 1);
lean_inc(v_a_68_);
lean_dec_ref_known(v_x_31_, 2);
v_lvl_u2081_49_ = v_a_67_;
v_lvl_u2082_50_ = v_a_68_;
v___y_51_ = v_a_32_;
v___y_52_ = v_a_33_;
v___y_53_ = v_a_34_;
v___y_54_ = v_a_35_;
goto v___jp_48_;
}
case 5:
{
lean_object* v_a_69_; 
v_a_69_ = lean_ctor_get(v_x_31_, 0);
lean_inc(v_a_69_);
lean_dec_ref_known(v_x_31_, 1);
return l_Lean_isLevelMVarAssignable___at___00Lean_Meta_hasAssignableLevelMVar_spec__0___redArg(v_a_69_, v_a_33_);
}
default: 
{
uint8_t v___x_72_; uint8_t v_tag_73_; lean_object* v___x_74_; 
lean_dec(v_x_31_);
v___x_72_ = 0;
v_tag_73_ = 0;
v___x_74_ = lean_box(v___x_72_);
struct lean_results_1 _res = {v___x_74_, v_tag_73_};
return _res;
}
}
v___jp_37_:
{
uint8_t v___x_43_; 
v___x_43_ = l_Lean_Level_hasMVar(v___y_42_);
if (v___x_43_ == 0)
{
uint8_t v_tag_44_; lean_object* v___x_45_; 
lean_dec(v___y_42_);
v_tag_44_ = 0;
v___x_45_ = lean_box(v___x_43_);
struct lean_results_1 _res = {v___x_45_, v_tag_44_};
return _res;
}
else
{
v_x_31_ = v___y_42_;
v_a_32_ = v___y_40_;
v_a_33_ = v___y_41_;
v_a_34_ = v___y_39_;
v_a_35_ = v___y_38_;
goto _start;
}
}
v___jp_48_:
{
uint8_t v___x_55_; 
v___x_55_ = l_Lean_Level_hasMVar(v_lvl_u2081_49_);
if (v___x_55_ == 0)
{
lean_dec(v_lvl_u2081_49_);
v___y_38_ = v___y_54_;
v___y_39_ = v___y_53_;
v___y_40_ = v___y_51_;
v___y_41_ = v___y_52_;
v___y_42_ = v_lvl_u2082_50_;
goto v___jp_37_;
}
else
{
lean_object* v___y_56_; uint8_t v___y_57_; uint8_t v___x_58_; 
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableLevelMVar(v_lvl_u2081_49_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v___y_56_ = _res.v0;
v___y_57_ = _res.v1;
}
v___x_58_ = lean_unbox(v___y_56_);
if (v___x_58_ == 0)
{
lean_dec(v___y_56_);
v___y_38_ = v___y_54_;
v___y_39_ = v___y_53_;
v___y_40_ = v___y_51_;
v___y_41_ = v___y_52_;
v___y_42_ = v_lvl_u2082_50_;
goto v___jp_37_;
}
else
{
lean_dec(v_lvl_u2082_50_);
struct lean_results_1 _res = {v___y_56_, v___y_57_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_hasAssignableLevelMVar___boxed(lean_object* v_x_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableLevelMVar(v_x_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg(lean_object* v_mvarId_82_, lean_object* v___y_83_){
_start:
{
lean_object* v___x_85_; lean_object* v_mctx_86_; lean_object* v_decl_87_; lean_object* v_depth_88_; lean_object* v_depth_89_; uint8_t v___x_90_; uint8_t v_tag_91_; lean_object* v___x_92_; 
v___x_85_ = lean_st_ref_get(v___y_83_);
v_mctx_86_ = lean_ctor_get(v___x_85_, 0);
lean_inc_ref(v_mctx_86_);
lean_dec(v___x_85_);
v_decl_87_ = l_Lean_MetavarContext_getDecl(v_mctx_86_, v_mvarId_82_);
v_depth_88_ = lean_ctor_get(v_decl_87_, 3);
lean_inc(v_depth_88_);
lean_dec_ref(v_decl_87_);
v_depth_89_ = lean_ctor_get(v_mctx_86_, 0);
lean_inc(v_depth_89_);
lean_dec_ref(v_mctx_86_);
v___x_90_ = lean_nat_dec_eq(v_depth_88_, v_depth_89_);
lean_dec(v_depth_89_);
lean_dec(v_depth_88_);
v_tag_91_ = 0;
v___x_92_ = lean_box(v___x_90_);
struct lean_results_1 _res = {v___x_92_, v_tag_91_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg___boxed(lean_object* v_mvarId_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg(v_mvarId_93_, v___y_94_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v___y_94_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0(lean_object* v_mvarId_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
return l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg(v_mvarId_97_, v___y_100_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___boxed(lean_object* v_mvarId_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0(v_mvarId_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg(lean_object* v_x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
if (!lean_is_scalar(v_x_114_))
{
lean_object* v_head_123_; lean_object* v_tail_124_; lean_object* v___y_125_; uint8_t v___y_126_; uint8_t v___x_127_; 
v_head_123_ = lean_ctor_get(v_x_114_, 0);
lean_inc(v_head_123_);
v_tail_124_ = lean_ctor_get(v_x_114_, 1);
lean_inc(v_tail_124_);
lean_dec_ref_known(v_x_114_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableLevelMVar(v_head_123_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
v___x_127_ = lean_unbox(v___y_125_);
if (v___x_127_ == 0)
{
lean_dec(v___y_125_);
v_x_114_ = v_tail_124_;
goto _start;
}
else
{
lean_dec(v_tail_124_);
struct lean_results_1 _res = {v___y_125_, v___y_126_};
return _res;
}
}
else
{
uint8_t v___x_120_; uint8_t v_tag_121_; lean_object* v___x_122_; 
v___x_120_ = 0;
v_tag_121_ = 0;
v___x_122_ = lean_box(v___x_120_);
struct lean_results_1 _res = {v___x_122_, v_tag_121_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg___boxed(lean_object* v_x_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg(v_x_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
return v_res_136_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg(lean_object* v_a_137_, lean_object* v_x_138_){
_start:
{
if (!lean_is_scalar(v_x_138_))
{
lean_object* v_key_140_; lean_object* v_tail_141_; uint8_t v___x_142_; 
v_key_140_ = lean_ctor_get(v_x_138_, 0);
v_tail_141_ = lean_ctor_get(v_x_138_, 2);
v___x_142_ = lean_expr_eqv(v_key_140_, v_a_137_);
if (v___x_142_ == 0)
{
v_x_138_ = v_tail_141_;
goto _start;
}
else
{
return v___x_142_;
}
}
else
{
uint8_t v___x_139_; 
v___x_139_ = 0;
return v___x_139_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg___boxed(lean_object* v_a_144_, lean_object* v_x_145_){
_start:
{
uint8_t v_res_146_; lean_object* v_r_147_; 
v_res_146_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg(v_a_144_, v_x_145_);
lean_dec(v_x_145_);
lean_dec_ref(v_a_144_);
v_r_147_ = lean_box(v_res_146_);
return v_r_147_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg(lean_object* v_m_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_buckets_150_; lean_object* v___x_151_; uint64_t v___x_152_; uint64_t v___x_153_; uint64_t v___x_154_; uint64_t v_fold_155_; uint64_t v___x_156_; uint64_t v___x_157_; uint64_t v___x_158_; size_t v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v_buckets_150_ = lean_ctor_get(v_m_148_, 1);
v___x_151_ = lean_array_get_size(v_buckets_150_);
v___x_152_ = l_Lean_Expr_hash(v_a_149_);
v___x_153_ = 32ULL;
v___x_154_ = lean_uint64_shift_right(v___x_152_, v___x_153_);
v_fold_155_ = lean_uint64_xor(v___x_152_, v___x_154_);
v___x_156_ = 16ULL;
v___x_157_ = lean_uint64_shift_right(v_fold_155_, v___x_156_);
v___x_158_ = lean_uint64_xor(v_fold_155_, v___x_157_);
v___x_159_ = lean_uint64_to_usize(v___x_158_);
v___x_160_ = lean_usize_of_nat(v___x_151_);
v___x_161_ = ((size_t)1ULL);
v___x_162_ = lean_usize_sub(v___x_160_, v___x_161_);
v___x_163_ = lean_usize_land(v___x_159_, v___x_162_);
v___x_164_ = lean_array_uget_borrowed(v_buckets_150_, v___x_163_);
v___x_165_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg(v_a_149_, v___x_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg___boxed(lean_object* v_m_166_, lean_object* v_a_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg(v_m_166_, v_a_167_);
lean_dec_ref(v_a_167_);
lean_dec_ref(v_m_166_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_x_170_, lean_object* v_x_171_){
_start:
{
if (!lean_is_scalar(v_x_171_))
{
lean_object* v_key_172_; lean_object* v_value_173_; lean_object* v_tail_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_197_; 
v_key_172_ = lean_ctor_get(v_x_171_, 0);
v_value_173_ = lean_ctor_get(v_x_171_, 1);
v_tail_174_ = lean_ctor_get(v_x_171_, 2);
v_isSharedCheck_197_ = !lean_is_exclusive(v_x_171_);
if (v_isSharedCheck_197_ == 0)
{
v___x_176_ = v_x_171_;
v_isShared_177_ = v_isSharedCheck_197_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_tail_174_);
lean_inc(v_value_173_);
lean_inc(v_key_172_);
lean_dec(v_x_171_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_197_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_178_; uint64_t v___x_179_; uint64_t v___x_180_; uint64_t v___x_181_; uint64_t v_fold_182_; uint64_t v___x_183_; uint64_t v___x_184_; uint64_t v___x_185_; size_t v___x_186_; size_t v___x_187_; size_t v___x_188_; size_t v___x_189_; size_t v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_178_ = lean_array_get_size(v_x_170_);
v___x_179_ = l_Lean_Expr_hash(v_key_172_);
v___x_180_ = 32ULL;
v___x_181_ = lean_uint64_shift_right(v___x_179_, v___x_180_);
v_fold_182_ = lean_uint64_xor(v___x_179_, v___x_181_);
v___x_183_ = 16ULL;
v___x_184_ = lean_uint64_shift_right(v_fold_182_, v___x_183_);
v___x_185_ = lean_uint64_xor(v_fold_182_, v___x_184_);
v___x_186_ = lean_uint64_to_usize(v___x_185_);
v___x_187_ = lean_usize_of_nat(v___x_178_);
v___x_188_ = ((size_t)1ULL);
v___x_189_ = lean_usize_sub(v___x_187_, v___x_188_);
v___x_190_ = lean_usize_land(v___x_186_, v___x_189_);
v___x_191_ = lean_array_uget_borrowed(v_x_170_, v___x_190_);
lean_inc(v___x_191_);
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 2, v___x_191_);
v___x_193_ = v___x_176_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_key_172_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_value_173_);
lean_ctor_set(v_reuseFailAlloc_196_, 2, v___x_191_);
v___x_193_ = v_reuseFailAlloc_196_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_194_; 
v___x_194_ = lean_array_uset(v_x_170_, v___x_190_, v___x_193_);
v_x_170_ = v___x_194_;
v_x_171_ = v_tail_174_;
goto _start;
}
}
}
else
{
return v_x_170_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6___redArg(lean_object* v_i_198_, lean_object* v_source_199_, lean_object* v_target_200_){
_start:
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = lean_array_get_size(v_source_199_);
v___x_202_ = lean_nat_dec_lt(v_i_198_, v___x_201_);
if (v___x_202_ == 0)
{
lean_dec_ref(v_source_199_);
lean_dec(v_i_198_);
return v_target_200_;
}
else
{
lean_object* v_xs_203_; lean_object* v_es_204_; lean_object* v___x_205_; lean_object* v_source_206_; lean_object* v_target_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v_xs_203_ = lean_ensure_exclusive_array(v_source_199_);
v_es_204_ = lean_array_fget_borrowed(v_xs_203_, v_i_198_);
v___x_205_ = lean_box(0);
v_source_206_ = lean_array_fset_exclusive_no_dec(v_xs_203_, v_i_198_, v___x_205_);
v_target_207_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6_spec__7___redArg(v_target_200_, v_es_204_);
v___x_208_ = lean_unsigned_to_nat(1u);
v___x_209_ = lean_nat_add(v_i_198_, v___x_208_);
lean_dec(v_i_198_);
v_i_198_ = v___x_209_;
v_source_199_ = v_source_206_;
v_target_200_ = v_target_207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5___redArg(lean_object* v_data_211_){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v_nbuckets_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_212_ = lean_array_get_size(v_data_211_);
v___x_213_ = lean_unsigned_to_nat(2u);
v_nbuckets_214_ = lean_nat_mul(v___x_212_, v___x_213_);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_box(0);
v___x_217_ = lean_mk_array(v_nbuckets_214_, v___x_216_);
v___x_218_ = lean_array_propagate_mark(v_data_211_, v___x_217_);
v___x_219_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6___redArg(v___x_215_, v_data_211_, v___x_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4___redArg(lean_object* v_m_220_, lean_object* v_a_221_, lean_object* v_b_222_){
_start:
{
lean_object* v_size_223_; lean_object* v_buckets_224_; lean_object* v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; uint64_t v_fold_229_; uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v___x_232_; size_t v___x_233_; size_t v___x_234_; size_t v___x_235_; size_t v___x_236_; size_t v___x_237_; lean_object* v_bkt_238_; uint8_t v___x_239_; 
v_size_223_ = lean_ctor_get(v_m_220_, 0);
v_buckets_224_ = lean_ctor_get(v_m_220_, 1);
v___x_225_ = lean_array_get_size(v_buckets_224_);
v___x_226_ = l_Lean_Expr_hash(v_a_221_);
v___x_227_ = 32ULL;
v___x_228_ = lean_uint64_shift_right(v___x_226_, v___x_227_);
v_fold_229_ = lean_uint64_xor(v___x_226_, v___x_228_);
v___x_230_ = 16ULL;
v___x_231_ = lean_uint64_shift_right(v_fold_229_, v___x_230_);
v___x_232_ = lean_uint64_xor(v_fold_229_, v___x_231_);
v___x_233_ = lean_uint64_to_usize(v___x_232_);
v___x_234_ = lean_usize_of_nat(v___x_225_);
v___x_235_ = ((size_t)1ULL);
v___x_236_ = lean_usize_sub(v___x_234_, v___x_235_);
v___x_237_ = lean_usize_land(v___x_233_, v___x_236_);
v_bkt_238_ = lean_array_uget_borrowed(v_buckets_224_, v___x_237_);
v___x_239_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg(v_a_221_, v_bkt_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_260_; 
lean_inc_ref(v_buckets_224_);
lean_inc(v_size_223_);
v_isSharedCheck_260_ = !lean_is_exclusive(v_m_220_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; lean_object* v_unused_262_; 
v_unused_261_ = lean_ctor_get(v_m_220_, 1);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_m_220_, 0);
lean_dec(v_unused_262_);
v___x_241_ = v_m_220_;
v_isShared_242_ = v_isSharedCheck_260_;
goto v_resetjp_240_;
}
else
{
lean_dec(v_m_220_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_260_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v_size_x27_244_; lean_object* v___x_245_; lean_object* v_buckets_x27_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_243_ = lean_unsigned_to_nat(1u);
v_size_x27_244_ = lean_nat_add(v_size_223_, v___x_243_);
lean_dec(v_size_223_);
lean_inc(v_bkt_238_);
v___x_245_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_245_, 0, v_a_221_);
lean_ctor_set(v___x_245_, 1, v_b_222_);
lean_ctor_set(v___x_245_, 2, v_bkt_238_);
v_buckets_x27_246_ = lean_array_uset(v_buckets_224_, v___x_237_, v___x_245_);
v___x_247_ = lean_unsigned_to_nat(4u);
v___x_248_ = lean_nat_mul(v_size_x27_244_, v___x_247_);
v___x_249_ = lean_unsigned_to_nat(3u);
v___x_250_ = lean_nat_div(v___x_248_, v___x_249_);
lean_dec(v___x_248_);
v___x_251_ = lean_array_get_size(v_buckets_x27_246_);
v___x_252_ = lean_nat_dec_le(v___x_250_, v___x_251_);
lean_dec(v___x_250_);
if (v___x_252_ == 0)
{
lean_object* v_val_253_; lean_object* v___x_255_; 
v_val_253_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5___redArg(v_buckets_x27_246_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v_val_253_);
lean_ctor_set(v___x_241_, 0, v_size_x27_244_);
v___x_255_ = v___x_241_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_size_x27_244_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_val_253_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
else
{
lean_object* v___x_258_; 
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v_buckets_x27_246_);
lean_ctor_set(v___x_241_, 0, v_size_x27_244_);
v___x_258_ = v___x_241_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_size_x27_244_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_buckets_x27_246_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
else
{
lean_dec(v_b_222_);
lean_dec_ref(v_a_221_);
return v_m_220_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go(lean_object* v_e_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_d_272_; lean_object* v_b_273_; lean_object* v___y_274_; lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; 
switch(lean_ptr_tag(v_e_264_))
{
case 2:
{
lean_object* v_mvarId_288_; 
v_mvarId_288_ = lean_ctor_get(v_e_264_, 0);
lean_inc(v_mvarId_288_);
lean_dec_ref_known(v_e_264_, 1);
return l_Lean_MVarId_isAssignable___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__0___redArg(v_mvarId_288_, v_a_267_);
}
case 3:
{
lean_object* v_u_291_; 
v_u_291_ = lean_ctor_get(v_e_264_, 0);
lean_inc(v_u_291_);
lean_dec_ref_known(v_e_264_, 1);
return l_Lean_Meta_hasAssignableLevelMVar(v_u_291_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
case 4:
{
lean_object* v_us_294_; 
v_us_294_ = lean_ctor_get(v_e_264_, 1);
lean_inc(v_us_294_);
lean_dec_ref_known(v_e_264_, 2);
return l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg(v_us_294_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
case 5:
{
lean_object* v_fn_297_; lean_object* v_arg_298_; lean_object* v___x_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
v_fn_297_ = lean_ctor_get(v_e_264_, 0);
lean_inc_ref(v_fn_297_);
v_arg_298_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_arg_298_);
lean_dec_ref_known(v_e_264_, 2);
v___x_299_ = ((lean_object*)(l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_299_, v_a_268_, v_a_269_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
lean_object* v___y_302_; uint8_t v___y_303_; 
lean_dec(v___y_300_);
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_fn_297_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_302_ = _res.v0;
v___y_303_ = _res.v1;
}
if (v___y_303_ == 0)
{
uint8_t v___x_304_; 
v___x_304_ = lean_unbox(v___y_302_);
if (v___x_304_ == 0)
{
lean_dec(v___y_302_);
return l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_arg_298_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
else
{
lean_dec_ref(v_arg_298_);
struct lean_results_1 _res = {v___y_302_, v___y_303_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_298_);
struct lean_results_1 _res = {v___y_302_, v___y_303_};
return _res;
}
}
else
{
uint8_t v_tag_307_; 
lean_dec_ref(v_arg_298_);
lean_dec_ref(v_fn_297_);
v_tag_307_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_307_};
return _res;
}
}
case 6:
{
lean_object* v_binderType_308_; lean_object* v_body_309_; 
v_binderType_308_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_binderType_308_);
v_body_309_ = lean_ctor_get(v_e_264_, 2);
lean_inc_ref(v_body_309_);
lean_dec_ref_known(v_e_264_, 3);
v_d_272_ = v_binderType_308_;
v_b_273_ = v_body_309_;
v___y_274_ = v_a_265_;
v___y_275_ = v_a_266_;
v___y_276_ = v_a_267_;
v___y_277_ = v_a_268_;
v___y_278_ = v_a_269_;
goto v___jp_271_;
}
case 7:
{
lean_object* v_binderType_310_; lean_object* v_body_311_; 
v_binderType_310_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_binderType_310_);
v_body_311_ = lean_ctor_get(v_e_264_, 2);
lean_inc_ref(v_body_311_);
lean_dec_ref_known(v_e_264_, 3);
v_d_272_ = v_binderType_310_;
v_b_273_ = v_body_311_;
v___y_274_ = v_a_265_;
v___y_275_ = v_a_266_;
v___y_276_ = v_a_267_;
v___y_277_ = v_a_268_;
v___y_278_ = v_a_269_;
goto v___jp_271_;
}
case 8:
{
lean_object* v_type_312_; lean_object* v_value_313_; lean_object* v_body_314_; lean_object* v___x_315_; lean_object* v___y_316_; uint8_t v___y_317_; 
v_type_312_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_type_312_);
v_value_313_ = lean_ctor_get(v_e_264_, 2);
lean_inc_ref(v_value_313_);
v_body_314_ = lean_ctor_get(v_e_264_, 3);
lean_inc_ref(v_body_314_);
lean_dec_ref_known(v_e_264_, 4);
v___x_315_ = ((lean_object*)(l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_315_, v_a_268_, v_a_269_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
lean_object* v___y_318_; uint8_t v___y_319_; 
lean_dec(v___y_316_);
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_type_312_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
uint8_t v___x_320_; 
v___x_320_ = lean_unbox(v___y_318_);
if (v___x_320_ == 0)
{
lean_object* v___y_321_; uint8_t v___y_322_; 
lean_dec(v___y_318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_value_313_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_321_ = _res.v0;
v___y_322_ = _res.v1;
}
if (v___y_322_ == 0)
{
uint8_t v___x_323_; 
v___x_323_ = lean_unbox(v___y_321_);
if (v___x_323_ == 0)
{
lean_dec(v___y_321_);
return l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_body_314_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
else
{
lean_dec_ref(v_body_314_);
struct lean_results_1 _res = {v___y_321_, v___y_322_};
return _res;
}
}
else
{
lean_dec_ref(v_body_314_);
struct lean_results_1 _res = {v___y_321_, v___y_322_};
return _res;
}
}
else
{
lean_dec_ref(v_body_314_);
lean_dec_ref(v_value_313_);
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
}
else
{
lean_dec_ref(v_body_314_);
lean_dec_ref(v_value_313_);
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
}
else
{
uint8_t v_tag_326_; 
lean_dec_ref(v_body_314_);
lean_dec_ref(v_value_313_);
lean_dec_ref(v_type_312_);
v_tag_326_ = 1;
struct lean_results_1 _res = {v___y_316_, v_tag_326_};
return _res;
}
}
case 10:
{
lean_object* v_expr_327_; 
v_expr_327_ = lean_ctor_get(v_e_264_, 1);
lean_inc_ref(v_expr_327_);
lean_dec_ref_known(v_e_264_, 2);
return l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_expr_327_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
case 11:
{
lean_object* v_struct_330_; 
v_struct_330_ = lean_ctor_get(v_e_264_, 2);
lean_inc_ref(v_struct_330_);
lean_dec_ref_known(v_e_264_, 3);
return l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_struct_330_, v_a_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
default: 
{
uint8_t v___x_333_; uint8_t v_tag_334_; lean_object* v___x_335_; 
lean_dec_ref(v_e_264_);
v___x_333_ = 0;
v_tag_334_ = 0;
v___x_335_ = lean_box(v___x_333_);
struct lean_results_1 _res = {v___x_335_, v_tag_334_};
return _res;
}
}
v___jp_271_:
{
lean_object* v___x_279_; lean_object* v___y_280_; uint8_t v___y_281_; 
v___x_279_ = ((lean_object*)(l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_279_, v___y_277_, v___y_278_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
if (v___y_281_ == 0)
{
lean_object* v___y_282_; uint8_t v___y_283_; 
lean_dec(v___y_280_);
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_d_272_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
uint8_t v___x_284_; 
v___x_284_ = lean_unbox(v___y_282_);
if (v___x_284_ == 0)
{
lean_dec(v___y_282_);
return l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_b_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
}
else
{
lean_dec_ref(v_b_273_);
struct lean_results_1 _res = {v___y_282_, v___y_283_};
return _res;
}
}
else
{
lean_dec_ref(v_b_273_);
struct lean_results_1 _res = {v___y_282_, v___y_283_};
return _res;
}
}
else
{
uint8_t v_tag_287_; 
lean_dec_ref(v_b_273_);
lean_dec_ref(v_d_272_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_280_, v_tag_287_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(lean_object* v_e_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_){
_start:
{
uint8_t v___x_343_; 
v___x_343_ = l_Lean_Expr_hasMVar(v_e_336_);
if (v___x_343_ == 0)
{
uint8_t v_tag_344_; lean_object* v___x_345_; 
lean_dec_ref(v_e_336_);
v_tag_344_ = 0;
v___x_345_ = lean_box(v___x_343_);
struct lean_results_1 _res = {v___x_345_, v_tag_344_};
return _res;
}
else
{
uint8_t v___x_346_; lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_346_ = 0;
v___x_347_ = lean_st_ref_get(v_a_337_);
v___x_348_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg(v___x_347_, v_e_336_);
lean_dec(v___x_347_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_349_ = lean_st_ref_take(v_a_337_);
v___x_350_ = lean_box(0);
lean_inc_ref(v_e_336_);
v___x_351_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4___redArg(v___x_349_, v_e_336_, v___x_350_);
v___x_352_ = lean_st_ref_put(v_a_337_, v___x_351_);
return l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go(v_e_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_);
}
else
{
uint8_t v_tag_355_; lean_object* v___x_356_; 
lean_dec_ref(v_e_336_);
v_tag_355_ = 0;
v___x_356_ = lean_box(v___x_346_);
struct lean_results_1 _res = {v___x_356_, v_tag_355_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit___boxed(lean_object* v_e_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit(v_e_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go___boxed(lean_object* v_e_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go(v_e_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec(v_a_366_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1(lean_object* v_x_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
return l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___redArg(v_x_373_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
}
}
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1___boxed(lean_object* v_x_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l_List_anyM___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go_spec__1(v_x_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
return v_res_389_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3(lean_object* v_00_u03b2_390_, lean_object* v_m_391_, lean_object* v_a_392_){
_start:
{
uint8_t v___x_393_; 
v___x_393_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___redArg(v_m_391_, v_a_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3___boxed(lean_object* v_00_u03b2_394_, lean_object* v_m_395_, lean_object* v_a_396_){
_start:
{
uint8_t v_res_397_; lean_object* v_r_398_; 
v_res_397_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3(v_00_u03b2_394_, v_m_395_, v_a_396_);
lean_dec_ref(v_a_396_);
lean_dec_ref(v_m_395_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4(lean_object* v_00_u03b2_399_, lean_object* v_m_400_, lean_object* v_a_401_, lean_object* v_b_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4___redArg(v_m_400_, v_a_401_, v_b_402_);
return v___x_403_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3(lean_object* v_00_u03b2_404_, lean_object* v_a_405_, lean_object* v_x_406_){
_start:
{
uint8_t v___x_407_; 
v___x_407_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___redArg(v_a_405_, v_x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3___boxed(lean_object* v_00_u03b2_408_, lean_object* v_a_409_, lean_object* v_x_410_){
_start:
{
uint8_t v_res_411_; lean_object* v_r_412_; 
v_res_411_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__3_spec__3(v_00_u03b2_408_, v_a_409_, v_x_410_);
lean_dec(v_x_410_);
lean_dec_ref(v_a_409_);
v_r_412_ = lean_box(v_res_411_);
return v_r_412_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5(lean_object* v_00_u03b2_413_, lean_object* v_data_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5___redArg(v_data_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_416_, lean_object* v_i_417_, lean_object* v_source_418_, lean_object* v_target_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6___redArg(v_i_417_, v_source_418_, v_target_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_421_, lean_object* v_x_422_, lean_object* v_x_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_visit_spec__4_spec__5_spec__6_spec__7___redArg(v_x_422_, v_x_423_);
return v___x_424_;
}
}
static lean_object* _init_l_Lean_Meta_hasAssignableMVar___closed__0(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_425_ = lean_box(0);
v___x_426_ = lean_unsigned_to_nat(16u);
v___x_427_ = lean_mk_array(v___x_426_, v___x_425_);
return v___x_427_;
}
}
static lean_object* _init_l_Lean_Meta_hasAssignableMVar___closed__1(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_obj_once(&l_Lean_Meta_hasAssignableMVar___closed__0, &l_Lean_Meta_hasAssignableMVar___closed__0_once, _init_l_Lean_Meta_hasAssignableMVar___closed__0);
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
return v___x_430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_hasAssignableMVar(lean_object* v_e_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
uint8_t v___x_437_; 
v___x_437_ = l_Lean_Expr_hasMVar(v_e_431_);
if (v___x_437_ == 0)
{
uint8_t v_tag_438_; lean_object* v___x_439_; 
lean_dec_ref(v_e_431_);
v_tag_438_ = 0;
v___x_439_ = lean_box(v___x_437_);
struct lean_results_1 _res = {v___x_439_, v_tag_438_};
return _res;
}
else
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___y_442_; uint8_t v___y_443_; 
v___x_440_ = lean_obj_once(&l_Lean_Meta_hasAssignableMVar___closed__1, &l_Lean_Meta_hasAssignableMVar___closed__1_once, _init_l_Lean_Meta_hasAssignableMVar___closed__1);
v___x_441_ = lean_st_mk_ref(v___x_440_);
{
struct lean_results_1 _res = l___private_Lean_Meta_HasAssignableMVar_0__Lean_Meta_hasAssignableMVar_go(v_e_431_, v___x_441_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___x_444_; uint8_t v_tag_445_; 
v___x_444_ = lean_st_ref_get(v___x_441_);
lean_dec(v___x_441_);
lean_dec(v___x_444_);
v_tag_445_ = 0;
struct lean_results_1 _res = {v___y_442_, v_tag_445_};
return _res;
}
else
{
lean_dec(v___x_441_);
struct lean_results_1 _res = {v___y_442_, v___y_443_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_hasAssignableMVar___boxed(lean_object* v_e_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableMVar(v_e_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
return v_res_452_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HasAssignableMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_HasAssignableMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_HasAssignableMVar(builtin);
}
#ifdef __cplusplus
}
#endif
