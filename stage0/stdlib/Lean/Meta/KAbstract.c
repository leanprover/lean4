// Lean compiler output
// Module: Lean.Meta.KAbstract
// Imports: public import Lean.HeadIndex public import Lean.Meta.Basic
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
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_toHeadIndex(lean_object*);
lean_object* l_Lean_Expr_headNumArgs(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t l_Lean_instBEqHeadIndex_beq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Occurrences_contains(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l_Lean_Meta_instBEqOccurrences_beq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__0;
static lean_once_cell_t l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_kabstract___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_kabstract___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_kabstract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v___x_6_ = lean_expr_eqv(v_key_4_, v_a_1_);
if (v___x_6_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_6_;
}
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_8_, lean_object* v_x_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(v_a_8_, v_x_9_);
lean_dec(v_x_9_);
lean_dec_ref(v_a_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(lean_object* v_m_12_, lean_object* v_a_13_){
_start:
{
lean_object* v_buckets_14_; lean_object* v___x_15_; uint64_t v___x_16_; uint64_t v___x_17_; uint64_t v___x_18_; uint64_t v_fold_19_; uint64_t v___x_20_; uint64_t v___x_21_; uint64_t v___x_22_; size_t v___x_23_; size_t v___x_24_; size_t v___x_25_; size_t v___x_26_; size_t v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; 
v_buckets_14_ = lean_ctor_get(v_m_12_, 1);
v___x_15_ = lean_array_get_size(v_buckets_14_);
v___x_16_ = l_Lean_Expr_hash(v_a_13_);
v___x_17_ = 32ULL;
v___x_18_ = lean_uint64_shift_right(v___x_16_, v___x_17_);
v_fold_19_ = lean_uint64_xor(v___x_16_, v___x_18_);
v___x_20_ = 16ULL;
v___x_21_ = lean_uint64_shift_right(v_fold_19_, v___x_20_);
v___x_22_ = lean_uint64_xor(v_fold_19_, v___x_21_);
v___x_23_ = lean_uint64_to_usize(v___x_22_);
v___x_24_ = lean_usize_of_nat(v___x_15_);
v___x_25_ = ((size_t)1ULL);
v___x_26_ = lean_usize_sub(v___x_24_, v___x_25_);
v___x_27_ = lean_usize_land(v___x_23_, v___x_26_);
v___x_28_ = lean_array_uget_borrowed(v_buckets_14_, v___x_27_);
v___x_29_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(v_a_13_, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg___boxed(lean_object* v_m_30_, lean_object* v_a_31_){
_start:
{
uint8_t v_res_32_; lean_object* v_r_33_; 
v_res_32_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(v_m_30_, v_a_31_);
lean_dec_ref(v_a_31_);
lean_dec_ref(v_m_30_);
v_r_33_ = lean_box(v_res_32_);
return v_r_33_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_34_, lean_object* v_x_35_){
_start:
{
if (!lean_is_scalar(v_x_35_))
{
lean_object* v_key_36_; lean_object* v_value_37_; lean_object* v_tail_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_61_; 
v_key_36_ = lean_ctor_get(v_x_35_, 0);
v_value_37_ = lean_ctor_get(v_x_35_, 1);
v_tail_38_ = lean_ctor_get(v_x_35_, 2);
v_isSharedCheck_61_ = !lean_is_exclusive(v_x_35_);
if (v_isSharedCheck_61_ == 0)
{
v___x_40_ = v_x_35_;
v_isShared_41_ = v_isSharedCheck_61_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_tail_38_);
lean_inc(v_value_37_);
lean_inc(v_key_36_);
lean_dec(v_x_35_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_61_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_42_; uint64_t v___x_43_; uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v_fold_46_; uint64_t v___x_47_; uint64_t v___x_48_; uint64_t v___x_49_; size_t v___x_50_; size_t v___x_51_; size_t v___x_52_; size_t v___x_53_; size_t v___x_54_; lean_object* v___x_55_; lean_object* v___x_57_; 
v___x_42_ = lean_array_get_size(v_x_34_);
v___x_43_ = l_Lean_Expr_hash(v_key_36_);
v___x_44_ = 32ULL;
v___x_45_ = lean_uint64_shift_right(v___x_43_, v___x_44_);
v_fold_46_ = lean_uint64_xor(v___x_43_, v___x_45_);
v___x_47_ = 16ULL;
v___x_48_ = lean_uint64_shift_right(v_fold_46_, v___x_47_);
v___x_49_ = lean_uint64_xor(v_fold_46_, v___x_48_);
v___x_50_ = lean_uint64_to_usize(v___x_49_);
v___x_51_ = lean_usize_of_nat(v___x_42_);
v___x_52_ = ((size_t)1ULL);
v___x_53_ = lean_usize_sub(v___x_51_, v___x_52_);
v___x_54_ = lean_usize_land(v___x_50_, v___x_53_);
v___x_55_ = lean_array_uget_borrowed(v_x_34_, v___x_54_);
lean_inc(v___x_55_);
if (v_isShared_41_ == 0)
{
lean_ctor_set(v___x_40_, 2, v___x_55_);
v___x_57_ = v___x_40_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_60_; 
v_reuseFailAlloc_60_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_60_, 0, v_key_36_);
lean_ctor_set(v_reuseFailAlloc_60_, 1, v_value_37_);
lean_ctor_set(v_reuseFailAlloc_60_, 2, v___x_55_);
v___x_57_ = v_reuseFailAlloc_60_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
lean_object* v___x_58_; 
v___x_58_ = lean_array_uset(v_x_34_, v___x_54_, v___x_57_);
v_x_34_ = v___x_58_;
v_x_35_ = v_tail_38_;
goto _start;
}
}
}
else
{
return v_x_34_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2___redArg(lean_object* v_i_62_, lean_object* v_source_63_, lean_object* v_target_64_){
_start:
{
lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_65_ = lean_array_get_size(v_source_63_);
v___x_66_ = lean_nat_dec_lt(v_i_62_, v___x_65_);
if (v___x_66_ == 0)
{
lean_dec_ref(v_source_63_);
lean_dec(v_i_62_);
return v_target_64_;
}
else
{
lean_object* v_xs_67_; lean_object* v_es_68_; lean_object* v___x_69_; lean_object* v_source_70_; lean_object* v_target_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v_xs_67_ = lean_ensure_exclusive_array(v_source_63_);
v_es_68_ = lean_array_fget_borrowed(v_xs_67_, v_i_62_);
v___x_69_ = lean_box(0);
v_source_70_ = lean_array_fset_exclusive_no_dec(v_xs_67_, v_i_62_, v___x_69_);
v_target_71_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4___redArg(v_target_64_, v_es_68_);
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = lean_nat_add(v_i_62_, v___x_72_);
lean_dec(v_i_62_);
v_i_62_ = v___x_73_;
v_source_63_ = v_source_70_;
v_target_64_ = v_target_71_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1___redArg(lean_object* v_data_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v_nbuckets_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_76_ = lean_array_get_size(v_data_75_);
v___x_77_ = lean_unsigned_to_nat(2u);
v_nbuckets_78_ = lean_nat_mul(v___x_76_, v___x_77_);
v___x_79_ = lean_unsigned_to_nat(0u);
v___x_80_ = lean_box(0);
v___x_81_ = lean_mk_array(v_nbuckets_78_, v___x_80_);
v___x_82_ = lean_array_propagate_mark(v_data_75_, v___x_81_);
v___x_83_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2___redArg(v___x_79_, v_data_75_, v___x_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0___redArg(lean_object* v_m_84_, lean_object* v_a_85_, lean_object* v_b_86_){
_start:
{
lean_object* v_size_87_; lean_object* v_buckets_88_; lean_object* v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v_fold_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v___x_96_; size_t v___x_97_; size_t v___x_98_; size_t v___x_99_; size_t v___x_100_; size_t v___x_101_; lean_object* v_bkt_102_; uint8_t v___x_103_; 
v_size_87_ = lean_ctor_get(v_m_84_, 0);
v_buckets_88_ = lean_ctor_get(v_m_84_, 1);
v___x_89_ = lean_array_get_size(v_buckets_88_);
v___x_90_ = l_Lean_Expr_hash(v_a_85_);
v___x_91_ = 32ULL;
v___x_92_ = lean_uint64_shift_right(v___x_90_, v___x_91_);
v_fold_93_ = lean_uint64_xor(v___x_90_, v___x_92_);
v___x_94_ = 16ULL;
v___x_95_ = lean_uint64_shift_right(v_fold_93_, v___x_94_);
v___x_96_ = lean_uint64_xor(v_fold_93_, v___x_95_);
v___x_97_ = lean_uint64_to_usize(v___x_96_);
v___x_98_ = lean_usize_of_nat(v___x_89_);
v___x_99_ = ((size_t)1ULL);
v___x_100_ = lean_usize_sub(v___x_98_, v___x_99_);
v___x_101_ = lean_usize_land(v___x_97_, v___x_100_);
v_bkt_102_ = lean_array_uget_borrowed(v_buckets_88_, v___x_101_);
v___x_103_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(v_a_85_, v_bkt_102_);
if (v___x_103_ == 0)
{
lean_object* v___x_105_; uint8_t v_isShared_106_; uint8_t v_isSharedCheck_124_; 
lean_inc_ref(v_buckets_88_);
lean_inc(v_size_87_);
v_isSharedCheck_124_ = !lean_is_exclusive(v_m_84_);
if (v_isSharedCheck_124_ == 0)
{
lean_object* v_unused_125_; lean_object* v_unused_126_; 
v_unused_125_ = lean_ctor_get(v_m_84_, 1);
lean_dec(v_unused_125_);
v_unused_126_ = lean_ctor_get(v_m_84_, 0);
lean_dec(v_unused_126_);
v___x_105_ = v_m_84_;
v_isShared_106_ = v_isSharedCheck_124_;
goto v_resetjp_104_;
}
else
{
lean_dec(v_m_84_);
v___x_105_ = lean_box(0);
v_isShared_106_ = v_isSharedCheck_124_;
goto v_resetjp_104_;
}
v_resetjp_104_:
{
lean_object* v___x_107_; lean_object* v_size_x27_108_; lean_object* v___x_109_; lean_object* v_buckets_x27_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_107_ = lean_unsigned_to_nat(1u);
v_size_x27_108_ = lean_nat_add(v_size_87_, v___x_107_);
lean_dec(v_size_87_);
lean_inc(v_bkt_102_);
v___x_109_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_109_, 0, v_a_85_);
lean_ctor_set(v___x_109_, 1, v_b_86_);
lean_ctor_set(v___x_109_, 2, v_bkt_102_);
v_buckets_x27_110_ = lean_array_uset(v_buckets_88_, v___x_101_, v___x_109_);
v___x_111_ = lean_unsigned_to_nat(4u);
v___x_112_ = lean_nat_mul(v_size_x27_108_, v___x_111_);
v___x_113_ = lean_unsigned_to_nat(3u);
v___x_114_ = lean_nat_div(v___x_112_, v___x_113_);
lean_dec(v___x_112_);
v___x_115_ = lean_array_get_size(v_buckets_x27_110_);
v___x_116_ = lean_nat_dec_le(v___x_114_, v___x_115_);
lean_dec(v___x_114_);
if (v___x_116_ == 0)
{
lean_object* v_val_117_; lean_object* v___x_119_; 
v_val_117_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1___redArg(v_buckets_x27_110_);
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 1, v_val_117_);
lean_ctor_set(v___x_105_, 0, v_size_x27_108_);
v___x_119_ = v___x_105_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_size_x27_108_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v_val_117_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
else
{
lean_object* v___x_122_; 
if (v_isShared_106_ == 0)
{
lean_ctor_set(v___x_105_, 1, v_buckets_x27_110_);
lean_ctor_set(v___x_105_, 0, v_size_x27_108_);
v___x_122_ = v___x_105_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_size_x27_108_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_buckets_x27_110_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
return v___x_122_;
}
}
}
}
else
{
lean_dec(v_b_86_);
lean_dec_ref(v_a_85_);
return v_m_84_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__0(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_127_ = lean_box(0);
v___x_128_ = lean_unsigned_to_nat(16u);
v___x_129_ = lean_mk_array(v___x_128_, v___x_127_);
return v___x_129_;
}
}
static lean_object* _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_130_ = lean_obj_once(&l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__0, &l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__0_once, _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__0);
v___x_131_ = lean_unsigned_to_nat(0u);
v___x_132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
lean_ctor_set(v___x_132_, 1, v___x_130_);
return v___x_132_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(lean_object* v_e_133_, lean_object* v_p_134_, lean_object* v_occs_135_, lean_object* v_pHeadIdx_136_, lean_object* v_pNumArgs_137_, lean_object* v_offset_138_, lean_object* v_x_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
switch(lean_ptr_tag(v_e_133_))
{
case 5:
{
lean_object* v_fn_146_; lean_object* v_arg_147_; lean_object* v___y_148_; uint8_t v___y_149_; 
v_fn_146_ = lean_ctor_get(v_e_133_, 0);
v_arg_147_ = lean_ctor_get(v_e_133_, 1);
lean_inc(v_offset_138_);
lean_inc_ref(v_fn_146_);
lean_inc_ref(v_p_134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_fn_146_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
if (v___y_149_ == 0)
{
lean_object* v___y_150_; uint8_t v___y_151_; 
lean_inc_ref(v_arg_147_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_arg_147_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
size_t v___x_152_; size_t v___x_153_; uint8_t v___x_154_; 
v___x_152_ = lean_ptr_addr(v_fn_146_);
v___x_153_ = lean_ptr_addr(v___y_148_);
v___x_154_ = lean_usize_dec_eq(v___x_152_, v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; uint8_t v_tag_156_; 
lean_dec_ref_known(v_e_133_, 2);
v___x_155_ = l_Lean_Expr_app___override(v___y_148_, v___y_150_);
v_tag_156_ = 0;
struct lean_results_1 _res = {v___x_155_, v_tag_156_};
return _res;
}
else
{
size_t v___x_157_; size_t v___x_158_; uint8_t v___x_159_; 
v___x_157_ = lean_ptr_addr(v_arg_147_);
v___x_158_ = lean_ptr_addr(v___y_150_);
v___x_159_ = lean_usize_dec_eq(v___x_157_, v___x_158_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; uint8_t v_tag_161_; 
lean_dec_ref_known(v_e_133_, 2);
v___x_160_ = l_Lean_Expr_app___override(v___y_148_, v___y_150_);
v_tag_161_ = 0;
struct lean_results_1 _res = {v___x_160_, v_tag_161_};
return _res;
}
else
{
uint8_t v_tag_162_; 
lean_dec(v___y_150_);
lean_dec(v___y_148_);
v_tag_162_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_162_};
return _res;
}
}
}
else
{
lean_dec(v___y_148_);
lean_dec_ref_known(v_e_133_, 2);
struct lean_results_1 _res = {v___y_150_, v___y_151_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_133_, 2);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
struct lean_results_1 _res = {v___y_148_, v___y_149_};
return _res;
}
}
case 10:
{
lean_object* v_data_163_; lean_object* v_expr_164_; lean_object* v___y_165_; uint8_t v___y_166_; 
v_data_163_ = lean_ctor_get(v_e_133_, 0);
v_expr_164_ = lean_ctor_get(v_e_133_, 1);
lean_inc_ref(v_expr_164_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_expr_164_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_165_ = _res.v0;
v___y_166_ = _res.v1;
}
if (v___y_166_ == 0)
{
size_t v___x_167_; size_t v___x_168_; uint8_t v___x_169_; 
v___x_167_ = lean_ptr_addr(v_expr_164_);
v___x_168_ = lean_ptr_addr(v___y_165_);
v___x_169_ = lean_usize_dec_eq(v___x_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
lean_inc(v_data_163_);
lean_dec_ref_known(v_e_133_, 2);
v___x_170_ = l_Lean_Expr_mdata___override(v_data_163_, v___y_165_);
v_tag_171_ = 0;
struct lean_results_1 _res = {v___x_170_, v_tag_171_};
return _res;
}
else
{
uint8_t v_tag_172_; 
lean_dec(v___y_165_);
v_tag_172_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_172_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_133_, 2);
struct lean_results_1 _res = {v___y_165_, v___y_166_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_173_; lean_object* v_idx_174_; lean_object* v_struct_175_; lean_object* v___y_176_; uint8_t v___y_177_; 
v_typeName_173_ = lean_ctor_get(v_e_133_, 0);
v_idx_174_ = lean_ctor_get(v_e_133_, 1);
v_struct_175_ = lean_ctor_get(v_e_133_, 2);
lean_inc_ref(v_struct_175_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_struct_175_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_176_ = _res.v0;
v___y_177_ = _res.v1;
}
if (v___y_177_ == 0)
{
size_t v___x_178_; size_t v___x_179_; uint8_t v___x_180_; 
v___x_178_ = lean_ptr_addr(v_struct_175_);
v___x_179_ = lean_ptr_addr(v___y_176_);
v___x_180_ = lean_usize_dec_eq(v___x_178_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; uint8_t v_tag_182_; 
lean_inc(v_idx_174_);
lean_inc(v_typeName_173_);
lean_dec_ref_known(v_e_133_, 3);
v___x_181_ = l_Lean_Expr_proj___override(v_typeName_173_, v_idx_174_, v___y_176_);
v_tag_182_ = 0;
struct lean_results_1 _res = {v___x_181_, v_tag_182_};
return _res;
}
else
{
uint8_t v_tag_183_; 
lean_dec(v___y_176_);
v_tag_183_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_183_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_133_, 3);
struct lean_results_1 _res = {v___y_176_, v___y_177_};
return _res;
}
}
case 8:
{
lean_object* v_declName_184_; lean_object* v_type_185_; lean_object* v_value_186_; lean_object* v_body_187_; uint8_t v_nondep_188_; lean_object* v___y_189_; uint8_t v___y_190_; 
v_declName_184_ = lean_ctor_get(v_e_133_, 0);
v_type_185_ = lean_ctor_get(v_e_133_, 1);
v_value_186_ = lean_ctor_get(v_e_133_, 2);
v_body_187_ = lean_ctor_get(v_e_133_, 3);
v_nondep_188_ = lean_ctor_get_uint8(v_e_133_, sizeof(void*)*4 + 8);
lean_inc(v_offset_138_);
lean_inc_ref(v_type_185_);
lean_inc_ref(v_p_134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_type_185_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_189_ = _res.v0;
v___y_190_ = _res.v1;
}
if (v___y_190_ == 0)
{
lean_object* v___y_191_; uint8_t v___y_192_; 
lean_inc(v_offset_138_);
lean_inc_ref(v_value_186_);
lean_inc_ref(v_p_134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_value_186_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_191_ = _res.v0;
v___y_192_ = _res.v1;
}
if (v___y_192_ == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___y_195_; uint8_t v___y_196_; 
v___x_193_ = lean_unsigned_to_nat(1u);
v___x_194_ = lean_nat_add(v_offset_138_, v___x_193_);
lean_dec(v_offset_138_);
lean_inc_ref(v_body_187_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_body_187_, v___x_194_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_195_ = _res.v0;
v___y_196_ = _res.v1;
}
if (v___y_196_ == 0)
{
size_t v___x_197_; size_t v___x_198_; uint8_t v___x_199_; 
v___x_197_ = lean_ptr_addr(v_type_185_);
v___x_198_ = lean_ptr_addr(v___y_189_);
v___x_199_ = lean_usize_dec_eq(v___x_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; uint8_t v_tag_201_; 
lean_inc(v_declName_184_);
lean_dec_ref_known(v_e_133_, 4);
v___x_200_ = l_Lean_Expr_letE___override(v_declName_184_, v___y_189_, v___y_191_, v___y_195_, v_nondep_188_);
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_201_};
return _res;
}
else
{
size_t v___x_202_; size_t v___x_203_; uint8_t v___x_204_; 
v___x_202_ = lean_ptr_addr(v_value_186_);
v___x_203_ = lean_ptr_addr(v___y_191_);
v___x_204_ = lean_usize_dec_eq(v___x_202_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; uint8_t v_tag_206_; 
lean_inc(v_declName_184_);
lean_dec_ref_known(v_e_133_, 4);
v___x_205_ = l_Lean_Expr_letE___override(v_declName_184_, v___y_189_, v___y_191_, v___y_195_, v_nondep_188_);
v_tag_206_ = 0;
struct lean_results_1 _res = {v___x_205_, v_tag_206_};
return _res;
}
else
{
size_t v___x_207_; size_t v___x_208_; uint8_t v___x_209_; 
v___x_207_ = lean_ptr_addr(v_body_187_);
v___x_208_ = lean_ptr_addr(v___y_195_);
v___x_209_ = lean_usize_dec_eq(v___x_207_, v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; uint8_t v_tag_211_; 
lean_inc(v_declName_184_);
lean_dec_ref_known(v_e_133_, 4);
v___x_210_ = l_Lean_Expr_letE___override(v_declName_184_, v___y_189_, v___y_191_, v___y_195_, v_nondep_188_);
v_tag_211_ = 0;
struct lean_results_1 _res = {v___x_210_, v_tag_211_};
return _res;
}
else
{
uint8_t v_tag_212_; 
lean_dec(v___y_195_);
lean_dec(v___y_191_);
lean_dec(v___y_189_);
v_tag_212_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_212_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_191_);
lean_dec(v___y_189_);
lean_dec_ref_known(v_e_133_, 4);
struct lean_results_1 _res = {v___y_195_, v___y_196_};
return _res;
}
}
else
{
lean_dec(v___y_189_);
lean_dec_ref_known(v_e_133_, 4);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
struct lean_results_1 _res = {v___y_191_, v___y_192_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_133_, 4);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
struct lean_results_1 _res = {v___y_189_, v___y_190_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_213_; lean_object* v_binderType_214_; lean_object* v_body_215_; uint8_t v_binderInfo_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
v_binderName_213_ = lean_ctor_get(v_e_133_, 0);
v_binderType_214_ = lean_ctor_get(v_e_133_, 1);
v_body_215_ = lean_ctor_get(v_e_133_, 2);
v_binderInfo_216_ = lean_ctor_get_uint8(v_e_133_, sizeof(void*)*3 + 8);
lean_inc(v_offset_138_);
lean_inc_ref(v_binderType_214_);
lean_inc_ref(v_p_134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_binderType_214_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = lean_nat_add(v_offset_138_, v___x_219_);
lean_dec(v_offset_138_);
lean_inc_ref(v_body_215_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_body_215_, v___x_220_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
if (v___y_222_ == 0)
{
size_t v___x_223_; size_t v___x_224_; uint8_t v___x_225_; 
v___x_223_ = lean_ptr_addr(v_binderType_214_);
v___x_224_ = lean_ptr_addr(v___y_217_);
v___x_225_ = lean_usize_dec_eq(v___x_223_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; uint8_t v_tag_227_; 
lean_inc(v_binderName_213_);
lean_dec_ref_known(v_e_133_, 3);
v___x_226_ = l_Lean_Expr_lam___override(v_binderName_213_, v___y_217_, v___y_221_, v_binderInfo_216_);
v_tag_227_ = 0;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
else
{
size_t v___x_228_; size_t v___x_229_; uint8_t v___x_230_; 
v___x_228_ = lean_ptr_addr(v_body_215_);
v___x_229_ = lean_ptr_addr(v___y_221_);
v___x_230_ = lean_usize_dec_eq(v___x_228_, v___x_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; uint8_t v_tag_232_; 
lean_inc(v_binderName_213_);
lean_dec_ref_known(v_e_133_, 3);
v___x_231_ = l_Lean_Expr_lam___override(v_binderName_213_, v___y_217_, v___y_221_, v_binderInfo_216_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
else
{
uint8_t v___x_233_; 
v___x_233_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_216_, v_binderInfo_216_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; uint8_t v_tag_235_; 
lean_inc(v_binderName_213_);
lean_dec_ref_known(v_e_133_, 3);
v___x_234_ = l_Lean_Expr_lam___override(v_binderName_213_, v___y_217_, v___y_221_, v_binderInfo_216_);
v_tag_235_ = 0;
struct lean_results_1 _res = {v___x_234_, v_tag_235_};
return _res;
}
else
{
uint8_t v_tag_236_; 
lean_dec(v___y_221_);
lean_dec(v___y_217_);
v_tag_236_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_236_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_217_);
lean_dec_ref_known(v_e_133_, 3);
struct lean_results_1 _res = {v___y_221_, v___y_222_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_133_, 3);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
struct lean_results_1 _res = {v___y_217_, v___y_218_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_237_; lean_object* v_binderType_238_; lean_object* v_body_239_; uint8_t v_binderInfo_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
v_binderName_237_ = lean_ctor_get(v_e_133_, 0);
v_binderType_238_ = lean_ctor_get(v_e_133_, 1);
v_body_239_ = lean_ctor_get(v_e_133_, 2);
v_binderInfo_240_ = lean_ctor_get_uint8(v_e_133_, sizeof(void*)*3 + 8);
lean_inc(v_offset_138_);
lean_inc_ref(v_binderType_238_);
lean_inc_ref(v_p_134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_binderType_238_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___y_245_; uint8_t v___y_246_; 
v___x_243_ = lean_unsigned_to_nat(1u);
v___x_244_ = lean_nat_add(v_offset_138_, v___x_243_);
lean_dec(v_offset_138_);
lean_inc_ref(v_body_239_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_body_239_, v___x_244_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
size_t v___x_247_; size_t v___x_248_; uint8_t v___x_249_; 
v___x_247_ = lean_ptr_addr(v_binderType_238_);
v___x_248_ = lean_ptr_addr(v___y_241_);
v___x_249_ = lean_usize_dec_eq(v___x_247_, v___x_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; uint8_t v_tag_251_; 
lean_inc(v_binderName_237_);
lean_dec_ref_known(v_e_133_, 3);
v___x_250_ = l_Lean_Expr_forallE___override(v_binderName_237_, v___y_241_, v___y_245_, v_binderInfo_240_);
v_tag_251_ = 0;
struct lean_results_1 _res = {v___x_250_, v_tag_251_};
return _res;
}
else
{
size_t v___x_252_; size_t v___x_253_; uint8_t v___x_254_; 
v___x_252_ = lean_ptr_addr(v_body_239_);
v___x_253_ = lean_ptr_addr(v___y_245_);
v___x_254_ = lean_usize_dec_eq(v___x_252_, v___x_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; uint8_t v_tag_256_; 
lean_inc(v_binderName_237_);
lean_dec_ref_known(v_e_133_, 3);
v___x_255_ = l_Lean_Expr_forallE___override(v_binderName_237_, v___y_241_, v___y_245_, v_binderInfo_240_);
v_tag_256_ = 0;
struct lean_results_1 _res = {v___x_255_, v_tag_256_};
return _res;
}
else
{
uint8_t v___x_257_; 
v___x_257_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_240_, v_binderInfo_240_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; uint8_t v_tag_259_; 
lean_inc(v_binderName_237_);
lean_dec_ref_known(v_e_133_, 3);
v___x_258_ = l_Lean_Expr_forallE___override(v_binderName_237_, v___y_241_, v___y_245_, v_binderInfo_240_);
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
else
{
uint8_t v_tag_260_; 
lean_dec(v___y_245_);
lean_dec(v___y_241_);
v_tag_260_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_260_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_241_);
lean_dec_ref_known(v_e_133_, 3);
struct lean_results_1 _res = {v___y_245_, v___y_246_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_133_, 3);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
struct lean_results_1 _res = {v___y_241_, v___y_242_};
return _res;
}
}
default: 
{
uint8_t v_tag_261_; 
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
v_tag_261_ = 0;
struct lean_results_1 _res = {v_e_133_, v_tag_261_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(lean_object* v_p_262_, lean_object* v_occs_263_, lean_object* v_pHeadIdx_264_, lean_object* v_pNumArgs_265_, lean_object* v_e_266_, lean_object* v_offset_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_){
_start:
{
uint8_t v___y_275_; lean_object* v___y_276_; lean_object* v_r_277_; lean_object* v___y_278_; uint8_t v___y_299_; lean_object* v___y_300_; uint8_t v___y_305_; uint8_t v___y_371_; 
switch(lean_ptr_tag(v_e_266_))
{
case 5:
{
uint8_t v___x_376_; 
v___x_376_ = 1;
v___y_371_ = v___x_376_;
goto v___jp_370_;
}
case 10:
{
uint8_t v___x_377_; 
v___x_377_ = 1;
v___y_371_ = v___x_377_;
goto v___jp_370_;
}
case 11:
{
uint8_t v___x_378_; 
v___x_378_ = 1;
v___y_371_ = v___x_378_;
goto v___jp_370_;
}
case 8:
{
uint8_t v___x_379_; 
v___x_379_ = 1;
v___y_371_ = v___x_379_;
goto v___jp_370_;
}
case 6:
{
uint8_t v___x_380_; 
v___x_380_ = 1;
v___y_371_ = v___x_380_;
goto v___jp_370_;
}
case 7:
{
uint8_t v___x_381_; 
v___x_381_ = 1;
v___y_371_ = v___x_381_;
goto v___jp_370_;
}
default: 
{
uint8_t v___x_382_; 
v___x_382_ = 0;
v___y_371_ = v___x_382_;
goto v___jp_370_;
}
}
v___jp_274_:
{
lean_object* v___x_279_; 
v___x_279_ = lean_st_ref_get(v___y_278_);
if (v___y_275_ == 0)
{
uint8_t v_tag_280_; 
lean_dec(v___x_279_);
lean_dec(v___y_276_);
lean_dec_ref(v_e_266_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v_r_277_, v_tag_280_};
return _res;
}
else
{
lean_object* v_fst_281_; uint8_t v___x_282_; 
v_fst_281_ = lean_ctor_get(v___x_279_, 0);
lean_inc(v_fst_281_);
lean_dec(v___x_279_);
v___x_282_ = lean_nat_dec_eq(v_fst_281_, v___y_276_);
lean_dec(v___y_276_);
lean_dec(v_fst_281_);
if (v___x_282_ == 0)
{
uint8_t v_tag_283_; 
lean_dec_ref(v_e_266_);
v_tag_283_ = 0;
struct lean_results_1 _res = {v_r_277_, v_tag_283_};
return _res;
}
else
{
lean_object* v___x_284_; lean_object* v_fst_285_; lean_object* v_snd_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_297_; 
v___x_284_ = lean_st_ref_take(v___y_278_);
v_fst_285_ = lean_ctor_get(v___x_284_, 0);
v_snd_286_ = lean_ctor_get(v___x_284_, 1);
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_284_);
if (v_isSharedCheck_297_ == 0)
{
v___x_288_ = v___x_284_;
v_isShared_289_ = v_isSharedCheck_297_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_snd_286_);
lean_inc(v_fst_285_);
lean_dec(v___x_284_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_297_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_293_; 
v___x_290_ = lean_box(0);
v___x_291_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0___redArg(v_snd_286_, v_e_266_, v___x_290_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 1, v___x_291_);
v___x_293_ = v___x_288_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_fst_285_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v___x_291_);
v___x_293_ = v_reuseFailAlloc_296_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v___x_294_; uint8_t v_tag_295_; 
v___x_294_ = lean_st_ref_put(v___y_278_, v___x_293_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v_r_277_, v_tag_295_};
return _res;
}
}
}
}
}
v___jp_298_:
{
lean_object* v___x_301_; lean_object* v___y_302_; uint8_t v___y_303_; 
v___x_301_ = lean_box(0);
lean_inc_ref(v_e_266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_266_, v_p_262_, v_occs_263_, v_pHeadIdx_264_, v_pNumArgs_265_, v_offset_267_, v___x_301_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_);
v___y_302_ = _res.v0;
v___y_303_ = _res.v1;
}
if (v___y_303_ == 0)
{
v___y_275_ = v___y_299_;
v___y_276_ = v___y_300_;
v_r_277_ = v___y_302_;
v___y_278_ = v_a_268_;
goto v___jp_274_;
}
else
{
lean_dec(v___y_300_);
lean_dec_ref(v_e_266_);
struct lean_results_1 _res = {v___y_302_, v___y_303_};
return _res;
}
}
v___jp_304_:
{
lean_object* v___x_306_; lean_object* v_fst_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_368_; 
v___x_306_ = lean_st_ref_get(v_a_268_);
v_fst_307_ = lean_ctor_get(v___x_306_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_306_);
if (v_isSharedCheck_368_ == 0)
{
lean_object* v_unused_369_; 
v_unused_369_ = lean_ctor_get(v___x_306_, 1);
lean_dec(v_unused_369_);
v___x_309_ = v___x_306_;
v_isShared_310_ = v_isSharedCheck_368_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_fst_307_);
lean_dec(v___x_306_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_368_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
uint8_t v___x_311_; 
v___x_311_ = l_Lean_Expr_hasLooseBVars(v_e_266_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; uint8_t v___x_313_; 
lean_inc_ref(v_e_266_);
v___x_312_ = l_Lean_Expr_toHeadIndex(v_e_266_);
v___x_313_ = l_Lean_instBEqHeadIndex_beq(v___x_312_, v_pHeadIdx_264_);
lean_dec(v___x_312_);
if (v___x_313_ == 0)
{
lean_del_object(v___x_309_);
v___y_299_ = v___y_305_;
v___y_300_ = v_fst_307_;
goto v___jp_298_;
}
else
{
lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_314_ = l_Lean_Expr_headNumArgs(v_e_266_);
v___x_315_ = lean_nat_dec_eq(v___x_314_, v_pNumArgs_265_);
lean_dec(v___x_314_);
if (v___x_315_ == 0)
{
lean_del_object(v___x_309_);
v___y_299_ = v___y_305_;
v___y_300_ = v_fst_307_;
goto v___jp_298_;
}
else
{
lean_object* v___x_316_; lean_object* v_mctx_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
v___x_316_ = lean_st_ref_get(v_a_270_);
v_mctx_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc_ref(v_mctx_317_);
lean_dec(v___x_316_);
lean_inc_ref(v_p_262_);
lean_inc_ref(v_e_266_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_266_, v_p_262_, v_a_269_, v_a_270_, v_a_271_, v_a_272_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
uint8_t v___x_320_; 
v___x_320_ = lean_unbox(v___y_318_);
lean_dec(v___y_318_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; lean_object* v___y_322_; uint8_t v___y_323_; 
lean_dec_ref(v_mctx_317_);
lean_del_object(v___x_309_);
v___x_321_ = lean_box(0);
lean_inc_ref(v_e_266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_266_, v_p_262_, v_occs_263_, v_pHeadIdx_264_, v_pNumArgs_265_, v_offset_267_, v___x_321_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_);
v___y_322_ = _res.v0;
v___y_323_ = _res.v1;
}
if (v___y_323_ == 0)
{
v___y_275_ = v___y_305_;
v___y_276_ = v_fst_307_;
v_r_277_ = v___y_322_;
v___y_278_ = v_a_268_;
goto v___jp_274_;
}
else
{
lean_dec(v_fst_307_);
lean_dec_ref(v_e_266_);
struct lean_results_1 _res = {v___y_322_, v___y_323_};
return _res;
}
}
else
{
uint8_t v___x_324_; 
v___x_324_ = l_Lean_Meta_Occurrences_contains(v_occs_263_, v_fst_307_);
if (v___x_324_ == 0)
{
lean_object* v___x_325_; lean_object* v_snd_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_353_; 
lean_del_object(v___x_309_);
v___x_325_ = lean_st_ref_take(v_a_268_);
v_snd_326_ = lean_ctor_get(v___x_325_, 1);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_325_);
if (v_isSharedCheck_353_ == 0)
{
lean_object* v_unused_354_; 
v_unused_354_ = lean_ctor_get(v___x_325_, 0);
lean_dec(v_unused_354_);
v___x_328_ = v___x_325_;
v_isShared_329_ = v_isSharedCheck_353_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_snd_326_);
lean_dec(v___x_325_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_353_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_333_; 
v___x_330_ = lean_unsigned_to_nat(1u);
v___x_331_ = lean_nat_add(v_fst_307_, v___x_330_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 0, v___x_331_);
v___x_333_ = v___x_328_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_331_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_snd_326_);
v___x_333_ = v_reuseFailAlloc_352_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v_cache_336_; lean_object* v_zetaDeltaFVarIds_337_; lean_object* v_postponed_338_; lean_object* v_diag_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_350_; 
v___x_334_ = lean_st_ref_put(v_a_268_, v___x_333_);
v___x_335_ = lean_st_ref_take(v_a_270_);
v_cache_336_ = lean_ctor_get(v___x_335_, 1);
v_zetaDeltaFVarIds_337_ = lean_ctor_get(v___x_335_, 2);
v_postponed_338_ = lean_ctor_get(v___x_335_, 3);
v_diag_339_ = lean_ctor_get(v___x_335_, 4);
v_isSharedCheck_350_ = !lean_is_exclusive(v___x_335_);
if (v_isSharedCheck_350_ == 0)
{
lean_object* v_unused_351_; 
v_unused_351_ = lean_ctor_get(v___x_335_, 0);
lean_dec(v_unused_351_);
v___x_341_ = v___x_335_;
v_isShared_342_ = v_isSharedCheck_350_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_diag_339_);
lean_inc(v_postponed_338_);
lean_inc(v_zetaDeltaFVarIds_337_);
lean_inc(v_cache_336_);
lean_dec(v___x_335_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_350_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 0, v_mctx_317_);
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_mctx_317_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_cache_336_);
lean_ctor_set(v_reuseFailAlloc_349_, 2, v_zetaDeltaFVarIds_337_);
lean_ctor_set(v_reuseFailAlloc_349_, 3, v_postponed_338_);
lean_ctor_set(v_reuseFailAlloc_349_, 4, v_diag_339_);
v___x_344_ = v_reuseFailAlloc_349_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___y_347_; uint8_t v___y_348_; 
v___x_345_ = lean_st_ref_put(v_a_270_, v___x_344_);
v___x_346_ = lean_box(0);
lean_inc_ref(v_e_266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_266_, v_p_262_, v_occs_263_, v_pHeadIdx_264_, v_pNumArgs_265_, v_offset_267_, v___x_346_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
v___y_275_ = v___y_305_;
v___y_276_ = v_fst_307_;
v_r_277_ = v___y_347_;
v___y_278_ = v_a_268_;
goto v___jp_274_;
}
else
{
lean_dec(v_fst_307_);
lean_dec_ref(v_e_266_);
struct lean_results_1 _res = {v___y_347_, v___y_348_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_359_; 
lean_dec_ref(v_mctx_317_);
lean_dec_ref(v_e_266_);
lean_dec_ref(v_p_262_);
v___x_355_ = lean_unsigned_to_nat(1u);
v___x_356_ = lean_nat_add(v_fst_307_, v___x_355_);
lean_dec(v_fst_307_);
v___x_357_ = lean_obj_once(&l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1, &l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1_once, _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1);
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 1, v___x_357_);
lean_ctor_set(v___x_309_, 0, v___x_356_);
v___x_359_ = v___x_309_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v___x_357_);
v___x_359_ = v_reuseFailAlloc_363_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v_tag_362_; 
v___x_360_ = lean_st_ref_swap(v_a_268_, v___x_359_);
lean_dec(v___x_360_);
v___x_361_ = l_Lean_mkBVar(v_offset_267_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_364_; 
lean_dec_ref(v_mctx_317_);
lean_del_object(v___x_309_);
lean_dec(v_fst_307_);
lean_dec(v_offset_267_);
lean_dec_ref(v_e_266_);
lean_dec_ref(v_p_262_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_318_, v_tag_364_};
return _res;
}
}
}
}
else
{
lean_object* v___x_365_; lean_object* v___y_366_; uint8_t v___y_367_; 
lean_del_object(v___x_309_);
v___x_365_ = lean_box(0);
lean_inc_ref(v_e_266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_266_, v_p_262_, v_occs_263_, v_pHeadIdx_264_, v_pNumArgs_265_, v_offset_267_, v___x_365_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_);
v___y_366_ = _res.v0;
v___y_367_ = _res.v1;
}
if (v___y_367_ == 0)
{
v___y_275_ = v___y_305_;
v___y_276_ = v_fst_307_;
v_r_277_ = v___y_366_;
v___y_278_ = v_a_268_;
goto v___jp_274_;
}
else
{
lean_dec(v_fst_307_);
lean_dec_ref(v_e_266_);
struct lean_results_1 _res = {v___y_366_, v___y_367_};
return _res;
}
}
}
}
v___jp_370_:
{
lean_object* v___x_372_; 
v___x_372_ = lean_st_ref_get(v_a_268_);
if (v___y_371_ == 0)
{
lean_dec(v___x_372_);
v___y_305_ = v___y_371_;
goto v___jp_304_;
}
else
{
lean_object* v_snd_373_; uint8_t v___x_374_; 
v_snd_373_ = lean_ctor_get(v___x_372_, 1);
lean_inc(v_snd_373_);
lean_dec(v___x_372_);
v___x_374_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(v_snd_373_, v_e_266_);
lean_dec(v_snd_373_);
if (v___x_374_ == 0)
{
v___y_305_ = v___y_371_;
goto v___jp_304_;
}
else
{
uint8_t v_tag_375_; 
lean_dec(v_offset_267_);
lean_dec_ref(v_p_262_);
v_tag_375_ = 0;
struct lean_results_1 _res = {v_e_266_, v_tag_375_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___boxed(lean_object* v_p_383_, lean_object* v_occs_384_, lean_object* v_pHeadIdx_385_, lean_object* v_pNumArgs_386_, lean_object* v_e_387_, lean_object* v_offset_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_383_, v_occs_384_, v_pHeadIdx_385_, v_pNumArgs_386_, v_e_387_, v_offset_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
lean_dec(v_a_391_);
lean_dec_ref(v_a_390_);
lean_dec(v_a_389_);
lean_dec(v_pNumArgs_386_);
lean_dec(v_pHeadIdx_385_);
lean_dec(v_occs_384_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0___boxed(lean_object* v_e_396_, lean_object* v_p_397_, lean_object* v_occs_398_, lean_object* v_pHeadIdx_399_, lean_object* v_pNumArgs_400_, lean_object* v_offset_401_, lean_object* v_x_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_396_, v_p_397_, v_occs_398_, v_pHeadIdx_399_, v_pNumArgs_400_, v_offset_401_, v_x_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec(v_pNumArgs_400_);
lean_dec(v_pHeadIdx_399_);
lean_dec(v_occs_398_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0(lean_object* v_00_u03b2_410_, lean_object* v_m_411_, lean_object* v_a_412_, lean_object* v_b_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0___redArg(v_m_411_, v_a_412_, v_b_413_);
return v___x_414_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1(lean_object* v_00_u03b2_415_, lean_object* v_m_416_, lean_object* v_a_417_){
_start:
{
uint8_t v___x_418_; 
v___x_418_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(v_m_416_, v_a_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___boxed(lean_object* v_00_u03b2_419_, lean_object* v_m_420_, lean_object* v_a_421_){
_start:
{
uint8_t v_res_422_; lean_object* v_r_423_; 
v_res_422_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1(v_00_u03b2_419_, v_m_420_, v_a_421_);
lean_dec_ref(v_a_421_);
lean_dec_ref(v_m_420_);
v_r_423_ = lean_box(v_res_422_);
return v_r_423_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0(lean_object* v_00_u03b2_424_, lean_object* v_a_425_, lean_object* v_x_426_){
_start:
{
uint8_t v___x_427_; 
v___x_427_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(v_a_425_, v_x_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_428_, lean_object* v_a_429_, lean_object* v_x_430_){
_start:
{
uint8_t v_res_431_; lean_object* v_r_432_; 
v_res_431_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0(v_00_u03b2_428_, v_a_429_, v_x_430_);
lean_dec(v_x_430_);
lean_dec_ref(v_a_429_);
v_r_432_ = lean_box(v_res_431_);
return v_r_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1(lean_object* v_00_u03b2_433_, lean_object* v_data_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1___redArg(v_data_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_436_, lean_object* v_i_437_, lean_object* v_source_438_, lean_object* v_target_439_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2___redArg(v_i_437_, v_source_438_, v_target_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_441_, lean_object* v_x_442_, lean_object* v_x_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4___redArg(v_x_442_, v_x_443_);
return v___x_444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(lean_object* v_e_445_, lean_object* v___y_446_){
_start:
{
uint8_t v___x_448_; 
v___x_448_ = l_Lean_Expr_hasMVar(v_e_445_);
if (v___x_448_ == 0)
{
uint8_t v_tag_449_; 
v_tag_449_ = 0;
struct lean_results_1 _res = {v_e_445_, v_tag_449_};
return _res;
}
else
{
lean_object* v___x_450_; lean_object* v_mctx_451_; lean_object* v___x_452_; lean_object* v_fst_453_; lean_object* v_snd_454_; lean_object* v___x_455_; lean_object* v_cache_456_; lean_object* v_zetaDeltaFVarIds_457_; lean_object* v_postponed_458_; lean_object* v_diag_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_468_; 
v___x_450_ = lean_st_ref_get(v___y_446_);
v_mctx_451_ = lean_ctor_get(v___x_450_, 0);
lean_inc_ref(v_mctx_451_);
lean_dec(v___x_450_);
v___x_452_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_445_, v_mctx_451_);
v_fst_453_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_fst_453_);
v_snd_454_ = lean_ctor_get(v___x_452_, 1);
lean_inc(v_snd_454_);
lean_dec_ref(v___x_452_);
v___x_455_ = lean_st_ref_take(v___y_446_);
v_cache_456_ = lean_ctor_get(v___x_455_, 1);
v_zetaDeltaFVarIds_457_ = lean_ctor_get(v___x_455_, 2);
v_postponed_458_ = lean_ctor_get(v___x_455_, 3);
v_diag_459_ = lean_ctor_get(v___x_455_, 4);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_468_ == 0)
{
lean_object* v_unused_469_; 
v_unused_469_ = lean_ctor_get(v___x_455_, 0);
lean_dec(v_unused_469_);
v___x_461_ = v___x_455_;
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_diag_459_);
lean_inc(v_postponed_458_);
lean_inc(v_zetaDeltaFVarIds_457_);
lean_inc(v_cache_456_);
lean_dec(v___x_455_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_468_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_464_; 
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v_snd_454_);
v___x_464_ = v___x_461_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_snd_454_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_cache_456_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_zetaDeltaFVarIds_457_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v_postponed_458_);
lean_ctor_set(v_reuseFailAlloc_467_, 4, v_diag_459_);
v___x_464_ = v_reuseFailAlloc_467_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
lean_object* v___x_465_; uint8_t v_tag_466_; 
v___x_465_ = lean_st_ref_put(v___y_446_, v___x_464_);
v_tag_466_ = 0;
struct lean_results_1 _res = {v_fst_453_, v_tag_466_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg___boxed(lean_object* v_e_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_res_473_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(v_e_470_, v___y_471_);
v_res_473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_473_, 0, _res.v0);
}
lean_dec(v___y_471_);
return v_res_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0(lean_object* v_e_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(v_e_474_, v___y_476_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___boxed(lean_object* v_e_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0(v_e_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
return v_res_488_;
}
}
static lean_object* _init_l_Lean_Meta_kabstract___closed__0(void){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_489_ = lean_obj_once(&l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1, &l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1_once, _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1);
v___x_490_ = lean_unsigned_to_nat(1u);
v___x_491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
lean_ctor_set(v___x_491_, 1, v___x_489_);
return v___x_491_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_kabstract(lean_object* v_e_492_, lean_object* v_p_493_, lean_object* v_occs_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v___y_500_; uint8_t v___y_501_; uint8_t v___x_512_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(v_e_492_, v_a_496_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
v___x_512_ = l_Lean_Expr_isFVar(v_p_493_);
if (v___x_512_ == 0)
{
goto v___jp_502_;
}
else
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = lean_box(0);
lean_inc(v_occs_494_);
v___x_514_ = l_Lean_Meta_instBEqOccurrences_beq(v_occs_494_, v___x_513_);
if (v___x_514_ == 0)
{
goto v___jp_502_;
}
else
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; uint8_t v_tag_519_; 
lean_dec(v_occs_494_);
v___x_515_ = lean_unsigned_to_nat(1u);
v___x_516_ = lean_mk_empty_array_with_capacity(v___x_515_);
v___x_517_ = lean_array_push(v___x_516_, v_p_493_);
v___x_518_ = lean_expr_abstract(v___y_500_, v___x_517_);
lean_dec_ref(v___x_517_);
lean_dec(v___y_500_);
v_tag_519_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_519_};
return _res;
}
}
v___jp_502_:
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___y_508_; uint8_t v___y_509_; 
lean_inc_ref(v_p_493_);
v___x_503_ = l_Lean_Expr_toHeadIndex(v_p_493_);
v___x_504_ = l_Lean_Expr_headNumArgs(v_p_493_);
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_obj_once(&l_Lean_Meta_kabstract___closed__0, &l_Lean_Meta_kabstract___closed__0_once, _init_l_Lean_Meta_kabstract___closed__0);
v___x_507_ = lean_st_mk_ref(v___x_506_);
{
struct lean_results_1 _res = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_493_, v_occs_494_, v___x_503_, v___x_504_, v___y_500_, v___x_505_, v___x_507_, v_a_495_, v_a_496_, v_a_497_, v_a_498_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
lean_dec(v___x_504_);
lean_dec(v___x_503_);
lean_dec(v_occs_494_);
if (v___y_509_ == 0)
{
lean_object* v___x_510_; uint8_t v_tag_511_; 
v___x_510_ = lean_st_ref_get(v___x_507_);
lean_dec(v___x_507_);
lean_dec(v___x_510_);
v_tag_511_ = 0;
struct lean_results_1 _res = {v___y_508_, v_tag_511_};
return _res;
}
else
{
lean_dec(v___x_507_);
struct lean_results_1 _res = {v___y_508_, v___y_509_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_kabstract___boxed(lean_object* v_e_520_, lean_object* v_p_521_, lean_object* v_occs_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v_e_520_, v_p_521_, v_occs_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_);
v_res_528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_528_, 0, _res.v0);
}
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
return v_res_528_;
}
}
lean_object* runtime_initialize_Lean_HeadIndex(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_KAbstract(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_HeadIndex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_KAbstract(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_HeadIndex(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_KAbstract(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_HeadIndex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_KAbstract(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_KAbstract(builtin);
}
#ifdef __cplusplus
}
#endif
