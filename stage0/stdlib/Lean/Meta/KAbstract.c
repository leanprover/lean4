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
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_kabstract___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_kabstract___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(lean_object* v_e_133_, lean_object* v_p_134_, lean_object* v_occs_135_, lean_object* v_pHeadIdx_136_, lean_object* v_pNumArgs_137_, lean_object* v_offset_138_, lean_object* v_x_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
switch(lean_ptr_tag(v_e_133_))
{
case 5:
{
lean_object* v_fn_146_; lean_object* v_arg_147_; lean_object* v___x_148_; 
v_fn_146_ = lean_ctor_get(v_e_133_, 0);
v_arg_147_ = lean_ctor_get(v_e_133_, 1);
lean_inc(v_offset_138_);
lean_inc_ref(v_fn_146_);
lean_inc_ref(v_p_134_);
v___x_148_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_fn_146_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_148_) == 0)
{
lean_object* v_a_149_; lean_object* v___x_150_; 
v_a_149_ = lean_ctor_get(v___x_148_, 0);
lean_inc(v_a_149_);
lean_dec_ref_known(v___x_148_, 1);
lean_inc_ref(v_arg_147_);
v___x_150_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_arg_147_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_150_) == 0)
{
lean_object* v_a_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_172_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_172_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_172_ == 0)
{
v___x_153_ = v___x_150_;
v_isShared_154_ = v_isSharedCheck_172_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_a_151_);
lean_dec(v___x_150_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_172_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
size_t v___x_155_; size_t v___x_156_; uint8_t v___x_157_; 
v___x_155_ = lean_ptr_addr(v_fn_146_);
v___x_156_ = lean_ptr_addr(v_a_149_);
v___x_157_ = lean_usize_dec_eq(v___x_155_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_160_; 
lean_dec_ref_known(v_e_133_, 2);
v___x_158_ = l_Lean_Expr_app___override(v_a_149_, v_a_151_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_158_);
v___x_160_ = v___x_153_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
else
{
size_t v___x_162_; size_t v___x_163_; uint8_t v___x_164_; 
v___x_162_ = lean_ptr_addr(v_arg_147_);
v___x_163_ = lean_ptr_addr(v_a_151_);
v___x_164_ = lean_usize_dec_eq(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_167_; 
lean_dec_ref_known(v_e_133_, 2);
v___x_165_ = l_Lean_Expr_app___override(v_a_149_, v_a_151_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_165_);
v___x_167_ = v___x_153_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_165_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
return v___x_167_;
}
}
else
{
lean_object* v___x_170_; 
lean_dec(v_a_151_);
lean_dec(v_a_149_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v_e_133_);
v___x_170_ = v___x_153_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v_e_133_);
v___x_170_ = v_reuseFailAlloc_171_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
return v___x_170_;
}
}
}
}
}
else
{
lean_dec(v_a_149_);
lean_dec_ref_known(v_e_133_, 2);
return v___x_150_;
}
}
else
{
lean_dec_ref_known(v_e_133_, 2);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
return v___x_148_;
}
}
case 10:
{
lean_object* v_data_173_; lean_object* v_expr_174_; lean_object* v___x_175_; 
v_data_173_ = lean_ctor_get(v_e_133_, 0);
v_expr_174_ = lean_ctor_get(v_e_133_, 1);
lean_inc_ref(v_expr_174_);
v___x_175_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_expr_174_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_175_) == 0)
{
lean_object* v_a_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_190_; 
v_a_176_ = lean_ctor_get(v___x_175_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v___x_175_);
if (v_isSharedCheck_190_ == 0)
{
v___x_178_ = v___x_175_;
v_isShared_179_ = v_isSharedCheck_190_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_a_176_);
lean_dec(v___x_175_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_190_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
size_t v___x_180_; size_t v___x_181_; uint8_t v___x_182_; 
v___x_180_ = lean_ptr_addr(v_expr_174_);
v___x_181_ = lean_ptr_addr(v_a_176_);
v___x_182_ = lean_usize_dec_eq(v___x_180_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_185_; 
lean_inc(v_data_173_);
lean_dec_ref_known(v_e_133_, 2);
v___x_183_ = l_Lean_Expr_mdata___override(v_data_173_, v_a_176_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v___x_183_);
v___x_185_ = v___x_178_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_183_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
else
{
lean_object* v___x_188_; 
lean_dec(v_a_176_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v_e_133_);
v___x_188_ = v___x_178_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_e_133_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_133_, 2);
return v___x_175_;
}
}
case 11:
{
lean_object* v_typeName_191_; lean_object* v_idx_192_; lean_object* v_struct_193_; lean_object* v___x_194_; 
v_typeName_191_ = lean_ctor_get(v_e_133_, 0);
v_idx_192_ = lean_ctor_get(v_e_133_, 1);
v_struct_193_ = lean_ctor_get(v_e_133_, 2);
lean_inc_ref(v_struct_193_);
v___x_194_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_struct_193_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_194_) == 0)
{
lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_209_; 
v_a_195_ = lean_ctor_get(v___x_194_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v___x_194_);
if (v_isSharedCheck_209_ == 0)
{
v___x_197_ = v___x_194_;
v_isShared_198_ = v_isSharedCheck_209_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_dec(v___x_194_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_209_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
size_t v___x_199_; size_t v___x_200_; uint8_t v___x_201_; 
v___x_199_ = lean_ptr_addr(v_struct_193_);
v___x_200_ = lean_ptr_addr(v_a_195_);
v___x_201_ = lean_usize_dec_eq(v___x_199_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; lean_object* v___x_204_; 
lean_inc(v_idx_192_);
lean_inc(v_typeName_191_);
lean_dec_ref_known(v_e_133_, 3);
v___x_202_ = l_Lean_Expr_proj___override(v_typeName_191_, v_idx_192_, v_a_195_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_202_);
v___x_204_ = v___x_197_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
else
{
lean_object* v___x_207_; 
lean_dec(v_a_195_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v_e_133_);
v___x_207_ = v___x_197_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v_e_133_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_133_, 3);
return v___x_194_;
}
}
case 8:
{
lean_object* v_declName_210_; lean_object* v_type_211_; lean_object* v_value_212_; lean_object* v_body_213_; uint8_t v_nondep_214_; lean_object* v___x_215_; 
v_declName_210_ = lean_ctor_get(v_e_133_, 0);
v_type_211_ = lean_ctor_get(v_e_133_, 1);
v_value_212_ = lean_ctor_get(v_e_133_, 2);
v_body_213_ = lean_ctor_get(v_e_133_, 3);
v_nondep_214_ = lean_ctor_get_uint8(v_e_133_, sizeof(void*)*4 + 8);
lean_inc(v_offset_138_);
lean_inc_ref(v_type_211_);
lean_inc_ref(v_p_134_);
v___x_215_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_type_211_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_215_) == 0)
{
lean_object* v_a_216_; lean_object* v___x_217_; 
v_a_216_ = lean_ctor_get(v___x_215_, 0);
lean_inc(v_a_216_);
lean_dec_ref_known(v___x_215_, 1);
lean_inc(v_offset_138_);
lean_inc_ref(v_value_212_);
lean_inc_ref(v_p_134_);
v___x_217_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_value_212_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_217_) == 0)
{
lean_object* v_a_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v_a_218_ = lean_ctor_get(v___x_217_, 0);
lean_inc(v_a_218_);
lean_dec_ref_known(v___x_217_, 1);
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = lean_nat_add(v_offset_138_, v___x_219_);
lean_dec(v_offset_138_);
lean_inc_ref(v_body_213_);
v___x_221_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_body_213_, v___x_220_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_221_) == 0)
{
lean_object* v_a_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_250_; 
v_a_222_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_250_ == 0)
{
v___x_224_ = v___x_221_;
v_isShared_225_ = v_isSharedCheck_250_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_a_222_);
lean_dec(v___x_221_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_250_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
size_t v___x_226_; size_t v___x_227_; uint8_t v___x_228_; 
v___x_226_ = lean_ptr_addr(v_type_211_);
v___x_227_ = lean_ptr_addr(v_a_216_);
v___x_228_ = lean_usize_dec_eq(v___x_226_, v___x_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; lean_object* v___x_231_; 
lean_inc(v_declName_210_);
lean_dec_ref_known(v_e_133_, 4);
v___x_229_ = l_Lean_Expr_letE___override(v_declName_210_, v_a_216_, v_a_218_, v_a_222_, v_nondep_214_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 0, v___x_229_);
v___x_231_ = v___x_224_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_229_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
else
{
size_t v___x_233_; size_t v___x_234_; uint8_t v___x_235_; 
v___x_233_ = lean_ptr_addr(v_value_212_);
v___x_234_ = lean_ptr_addr(v_a_218_);
v___x_235_ = lean_usize_dec_eq(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v___x_238_; 
lean_inc(v_declName_210_);
lean_dec_ref_known(v_e_133_, 4);
v___x_236_ = l_Lean_Expr_letE___override(v_declName_210_, v_a_216_, v_a_218_, v_a_222_, v_nondep_214_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 0, v___x_236_);
v___x_238_ = v___x_224_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_236_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
else
{
size_t v___x_240_; size_t v___x_241_; uint8_t v___x_242_; 
v___x_240_ = lean_ptr_addr(v_body_213_);
v___x_241_ = lean_ptr_addr(v_a_222_);
v___x_242_ = lean_usize_dec_eq(v___x_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_245_; 
lean_inc(v_declName_210_);
lean_dec_ref_known(v_e_133_, 4);
v___x_243_ = l_Lean_Expr_letE___override(v_declName_210_, v_a_216_, v_a_218_, v_a_222_, v_nondep_214_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 0, v___x_243_);
v___x_245_ = v___x_224_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
else
{
lean_object* v___x_248_; 
lean_dec(v_a_222_);
lean_dec(v_a_218_);
lean_dec(v_a_216_);
if (v_isShared_225_ == 0)
{
lean_ctor_set(v___x_224_, 0, v_e_133_);
v___x_248_ = v___x_224_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_e_133_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
}
}
}
}
else
{
lean_dec(v_a_218_);
lean_dec(v_a_216_);
lean_dec_ref_known(v_e_133_, 4);
return v___x_221_;
}
}
else
{
lean_dec(v_a_216_);
lean_dec_ref_known(v_e_133_, 4);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
return v___x_217_;
}
}
else
{
lean_dec_ref_known(v_e_133_, 4);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
return v___x_215_;
}
}
case 6:
{
lean_object* v_binderName_251_; lean_object* v_binderType_252_; lean_object* v_body_253_; uint8_t v_binderInfo_254_; lean_object* v___x_255_; 
v_binderName_251_ = lean_ctor_get(v_e_133_, 0);
v_binderType_252_ = lean_ctor_get(v_e_133_, 1);
v_body_253_ = lean_ctor_get(v_e_133_, 2);
v_binderInfo_254_ = lean_ctor_get_uint8(v_e_133_, sizeof(void*)*3 + 8);
lean_inc(v_offset_138_);
lean_inc_ref(v_binderType_252_);
lean_inc_ref(v_p_134_);
v___x_255_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_binderType_252_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_a_256_);
lean_dec_ref_known(v___x_255_, 1);
v___x_257_ = lean_unsigned_to_nat(1u);
v___x_258_ = lean_nat_add(v_offset_138_, v___x_257_);
lean_dec(v_offset_138_);
lean_inc_ref(v_body_253_);
v___x_259_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_body_253_, v___x_258_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_259_) == 0)
{
lean_object* v_a_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_286_; 
v_a_260_ = lean_ctor_get(v___x_259_, 0);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_259_);
if (v_isSharedCheck_286_ == 0)
{
v___x_262_ = v___x_259_;
v_isShared_263_ = v_isSharedCheck_286_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_a_260_);
lean_dec(v___x_259_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_286_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
size_t v___x_264_; size_t v___x_265_; uint8_t v___x_266_; 
v___x_264_ = lean_ptr_addr(v_binderType_252_);
v___x_265_ = lean_ptr_addr(v_a_256_);
v___x_266_ = lean_usize_dec_eq(v___x_264_, v___x_265_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___x_269_; 
lean_inc(v_binderName_251_);
lean_dec_ref_known(v_e_133_, 3);
v___x_267_ = l_Lean_Expr_lam___override(v_binderName_251_, v_a_256_, v_a_260_, v_binderInfo_254_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v___x_267_);
v___x_269_ = v___x_262_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
else
{
size_t v___x_271_; size_t v___x_272_; uint8_t v___x_273_; 
v___x_271_ = lean_ptr_addr(v_body_253_);
v___x_272_ = lean_ptr_addr(v_a_260_);
v___x_273_ = lean_usize_dec_eq(v___x_271_, v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; lean_object* v___x_276_; 
lean_inc(v_binderName_251_);
lean_dec_ref_known(v_e_133_, 3);
v___x_274_ = l_Lean_Expr_lam___override(v_binderName_251_, v_a_256_, v_a_260_, v_binderInfo_254_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v___x_274_);
v___x_276_ = v___x_262_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_274_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
else
{
uint8_t v___x_278_; 
v___x_278_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_254_, v_binderInfo_254_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; lean_object* v___x_281_; 
lean_inc(v_binderName_251_);
lean_dec_ref_known(v_e_133_, 3);
v___x_279_ = l_Lean_Expr_lam___override(v_binderName_251_, v_a_256_, v_a_260_, v_binderInfo_254_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v___x_279_);
v___x_281_ = v___x_262_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
else
{
lean_object* v___x_284_; 
lean_dec(v_a_260_);
lean_dec(v_a_256_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 0, v_e_133_);
v___x_284_ = v___x_262_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_e_133_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
}
}
}
else
{
lean_dec(v_a_256_);
lean_dec_ref_known(v_e_133_, 3);
return v___x_259_;
}
}
else
{
lean_dec_ref_known(v_e_133_, 3);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
return v___x_255_;
}
}
case 7:
{
lean_object* v_binderName_287_; lean_object* v_binderType_288_; lean_object* v_body_289_; uint8_t v_binderInfo_290_; lean_object* v___x_291_; 
v_binderName_287_ = lean_ctor_get(v_e_133_, 0);
v_binderType_288_ = lean_ctor_get(v_e_133_, 1);
v_body_289_ = lean_ctor_get(v_e_133_, 2);
v_binderInfo_290_ = lean_ctor_get_uint8(v_e_133_, sizeof(void*)*3 + 8);
lean_inc(v_offset_138_);
lean_inc_ref(v_binderType_288_);
lean_inc_ref(v_p_134_);
v___x_291_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_binderType_288_, v_offset_138_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_291_) == 0)
{
lean_object* v_a_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v_a_292_ = lean_ctor_get(v___x_291_, 0);
lean_inc(v_a_292_);
lean_dec_ref_known(v___x_291_, 1);
v___x_293_ = lean_unsigned_to_nat(1u);
v___x_294_ = lean_nat_add(v_offset_138_, v___x_293_);
lean_dec(v_offset_138_);
lean_inc_ref(v_body_289_);
v___x_295_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_134_, v_occs_135_, v_pHeadIdx_136_, v_pNumArgs_137_, v_body_289_, v___x_294_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
if (lean_ptr_tag(v___x_295_) == 0)
{
lean_object* v_a_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_322_; 
v_a_296_ = lean_ctor_get(v___x_295_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v___x_295_);
if (v_isSharedCheck_322_ == 0)
{
v___x_298_ = v___x_295_;
v_isShared_299_ = v_isSharedCheck_322_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_a_296_);
lean_dec(v___x_295_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_322_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
size_t v___x_300_; size_t v___x_301_; uint8_t v___x_302_; 
v___x_300_ = lean_ptr_addr(v_binderType_288_);
v___x_301_ = lean_ptr_addr(v_a_292_);
v___x_302_ = lean_usize_dec_eq(v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_305_; 
lean_inc(v_binderName_287_);
lean_dec_ref_known(v_e_133_, 3);
v___x_303_ = l_Lean_Expr_forallE___override(v_binderName_287_, v_a_292_, v_a_296_, v_binderInfo_290_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 0, v___x_303_);
v___x_305_ = v___x_298_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_303_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
else
{
size_t v___x_307_; size_t v___x_308_; uint8_t v___x_309_; 
v___x_307_ = lean_ptr_addr(v_body_289_);
v___x_308_ = lean_ptr_addr(v_a_296_);
v___x_309_ = lean_usize_dec_eq(v___x_307_, v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_312_; 
lean_inc(v_binderName_287_);
lean_dec_ref_known(v_e_133_, 3);
v___x_310_ = l_Lean_Expr_forallE___override(v_binderName_287_, v_a_292_, v_a_296_, v_binderInfo_290_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 0, v___x_310_);
v___x_312_ = v___x_298_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_310_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
else
{
uint8_t v___x_314_; 
v___x_314_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_290_, v_binderInfo_290_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; lean_object* v___x_317_; 
lean_inc(v_binderName_287_);
lean_dec_ref_known(v_e_133_, 3);
v___x_315_ = l_Lean_Expr_forallE___override(v_binderName_287_, v_a_292_, v_a_296_, v_binderInfo_290_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 0, v___x_315_);
v___x_317_ = v___x_298_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___x_315_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
return v___x_317_;
}
}
else
{
lean_object* v___x_320_; 
lean_dec(v_a_296_);
lean_dec(v_a_292_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 0, v_e_133_);
v___x_320_ = v___x_298_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_e_133_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
}
}
else
{
lean_dec(v_a_292_);
lean_dec_ref_known(v_e_133_, 3);
return v___x_295_;
}
}
else
{
lean_dec_ref_known(v_e_133_, 3);
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
return v___x_291_;
}
}
default: 
{
lean_object* v___x_323_; 
lean_dec(v_offset_138_);
lean_dec_ref(v_p_134_);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v_e_133_);
return v___x_323_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(lean_object* v_p_324_, lean_object* v_occs_325_, lean_object* v_pHeadIdx_326_, lean_object* v_pNumArgs_327_, lean_object* v_e_328_, lean_object* v_offset_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
uint8_t v___y_337_; lean_object* v___y_338_; lean_object* v_r_339_; lean_object* v___y_340_; uint8_t v___y_361_; lean_object* v___y_362_; uint8_t v___y_367_; uint8_t v___y_446_; 
switch(lean_ptr_tag(v_e_328_))
{
case 5:
{
uint8_t v___x_451_; 
v___x_451_ = 1;
v___y_446_ = v___x_451_;
goto v___jp_445_;
}
case 10:
{
uint8_t v___x_452_; 
v___x_452_ = 1;
v___y_446_ = v___x_452_;
goto v___jp_445_;
}
case 11:
{
uint8_t v___x_453_; 
v___x_453_ = 1;
v___y_446_ = v___x_453_;
goto v___jp_445_;
}
case 8:
{
uint8_t v___x_454_; 
v___x_454_ = 1;
v___y_446_ = v___x_454_;
goto v___jp_445_;
}
case 6:
{
uint8_t v___x_455_; 
v___x_455_ = 1;
v___y_446_ = v___x_455_;
goto v___jp_445_;
}
case 7:
{
uint8_t v___x_456_; 
v___x_456_ = 1;
v___y_446_ = v___x_456_;
goto v___jp_445_;
}
default: 
{
uint8_t v___x_457_; 
v___x_457_ = 0;
v___y_446_ = v___x_457_;
goto v___jp_445_;
}
}
v___jp_336_:
{
lean_object* v___x_341_; 
v___x_341_ = lean_st_ref_get(v___y_340_);
if (v___y_337_ == 0)
{
lean_object* v___x_342_; 
lean_dec(v___x_341_);
lean_dec(v___y_338_);
lean_dec_ref(v_e_328_);
v___x_342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_342_, 0, v_r_339_);
return v___x_342_;
}
else
{
lean_object* v_fst_343_; uint8_t v___x_344_; 
v_fst_343_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_fst_343_);
lean_dec(v___x_341_);
v___x_344_ = lean_nat_dec_eq(v_fst_343_, v___y_338_);
lean_dec(v___y_338_);
lean_dec(v_fst_343_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; 
lean_dec_ref(v_e_328_);
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v_r_339_);
return v___x_345_;
}
else
{
lean_object* v___x_346_; lean_object* v_fst_347_; lean_object* v_snd_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_359_; 
v___x_346_ = lean_st_ref_take(v___y_340_);
v_fst_347_ = lean_ctor_get(v___x_346_, 0);
v_snd_348_ = lean_ctor_get(v___x_346_, 1);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_346_);
if (v_isSharedCheck_359_ == 0)
{
v___x_350_ = v___x_346_;
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_snd_348_);
lean_inc(v_fst_347_);
lean_dec(v___x_346_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_359_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_355_; 
v___x_352_ = lean_box(0);
v___x_353_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0___redArg(v_snd_348_, v_e_328_, v___x_352_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v___x_353_);
v___x_355_ = v___x_350_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_fst_347_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v___x_353_);
v___x_355_ = v_reuseFailAlloc_358_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_st_ref_put(v___y_340_, v___x_355_);
v___x_357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_357_, 0, v_r_339_);
return v___x_357_;
}
}
}
}
}
v___jp_360_:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_box(0);
lean_inc_ref(v_e_328_);
v___x_364_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_328_, v_p_324_, v_occs_325_, v_pHeadIdx_326_, v_pNumArgs_327_, v_offset_329_, v___x_363_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
if (lean_ptr_tag(v___x_364_) == 0)
{
lean_object* v_a_365_; 
v_a_365_ = lean_ctor_get(v___x_364_, 0);
lean_inc(v_a_365_);
lean_dec_ref_known(v___x_364_, 1);
v___y_337_ = v___y_361_;
v___y_338_ = v___y_362_;
v_r_339_ = v_a_365_;
v___y_340_ = v_a_330_;
goto v___jp_336_;
}
else
{
lean_dec(v___y_362_);
lean_dec_ref(v_e_328_);
return v___x_364_;
}
}
v___jp_366_:
{
lean_object* v___x_368_; lean_object* v_fst_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_443_; 
v___x_368_ = lean_st_ref_get(v_a_330_);
v_fst_369_ = lean_ctor_get(v___x_368_, 0);
v_isSharedCheck_443_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_443_ == 0)
{
lean_object* v_unused_444_; 
v_unused_444_ = lean_ctor_get(v___x_368_, 1);
lean_dec(v_unused_444_);
v___x_371_ = v___x_368_;
v_isShared_372_ = v_isSharedCheck_443_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_fst_369_);
lean_dec(v___x_368_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_443_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
uint8_t v___x_373_; 
v___x_373_ = l_Lean_Expr_hasLooseBVars(v_e_328_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; uint8_t v___x_375_; 
lean_inc_ref(v_e_328_);
v___x_374_ = l_Lean_Expr_toHeadIndex(v_e_328_);
v___x_375_ = l_Lean_instBEqHeadIndex_beq(v___x_374_, v_pHeadIdx_326_);
lean_dec(v___x_374_);
if (v___x_375_ == 0)
{
lean_del_object(v___x_371_);
v___y_361_ = v___y_367_;
v___y_362_ = v_fst_369_;
goto v___jp_360_;
}
else
{
lean_object* v___x_376_; uint8_t v___x_377_; 
v___x_376_ = l_Lean_Expr_headNumArgs(v_e_328_);
v___x_377_ = lean_nat_dec_eq(v___x_376_, v_pNumArgs_327_);
lean_dec(v___x_376_);
if (v___x_377_ == 0)
{
lean_del_object(v___x_371_);
v___y_361_ = v___y_367_;
v___y_362_ = v_fst_369_;
goto v___jp_360_;
}
else
{
lean_object* v___x_378_; lean_object* v_mctx_379_; lean_object* v___x_380_; 
v___x_378_ = lean_st_ref_get(v_a_332_);
v_mctx_379_ = lean_ctor_get(v___x_378_, 0);
lean_inc_ref(v_mctx_379_);
lean_dec(v___x_378_);
lean_inc_ref(v_p_324_);
lean_inc_ref(v_e_328_);
v___x_380_ = l_Lean_Meta_isExprDefEq(v_e_328_, v_p_324_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
if (lean_ptr_tag(v___x_380_) == 0)
{
lean_object* v_a_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_431_; 
v_a_381_ = lean_ctor_get(v___x_380_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_380_);
if (v_isSharedCheck_431_ == 0)
{
v___x_383_ = v___x_380_;
v_isShared_384_ = v_isSharedCheck_431_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_a_381_);
lean_dec(v___x_380_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_431_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
uint8_t v___x_385_; 
v___x_385_ = lean_unbox(v_a_381_);
lean_dec(v_a_381_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; lean_object* v___x_387_; 
lean_del_object(v___x_383_);
lean_dec_ref(v_mctx_379_);
lean_del_object(v___x_371_);
v___x_386_ = lean_box(0);
lean_inc_ref(v_e_328_);
v___x_387_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_328_, v_p_324_, v_occs_325_, v_pHeadIdx_326_, v_pNumArgs_327_, v_offset_329_, v___x_386_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
if (lean_ptr_tag(v___x_387_) == 0)
{
lean_object* v_a_388_; 
v_a_388_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_387_, 1);
v___y_337_ = v___y_367_;
v___y_338_ = v_fst_369_;
v_r_339_ = v_a_388_;
v___y_340_ = v_a_330_;
goto v___jp_336_;
}
else
{
lean_dec(v_fst_369_);
lean_dec_ref(v_e_328_);
return v___x_387_;
}
}
else
{
uint8_t v___x_389_; 
v___x_389_ = l_Lean_Meta_Occurrences_contains(v_occs_325_, v_fst_369_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; lean_object* v_snd_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_418_; 
lean_del_object(v___x_383_);
lean_del_object(v___x_371_);
v___x_390_ = lean_st_ref_take(v_a_330_);
v_snd_391_ = lean_ctor_get(v___x_390_, 1);
v_isSharedCheck_418_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_418_ == 0)
{
lean_object* v_unused_419_; 
v_unused_419_ = lean_ctor_get(v___x_390_, 0);
lean_dec(v_unused_419_);
v___x_393_ = v___x_390_;
v_isShared_394_ = v_isSharedCheck_418_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_snd_391_);
lean_dec(v___x_390_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_418_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_nat_add(v_fst_369_, v___x_395_);
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 0, v___x_396_);
v___x_398_ = v___x_393_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v___x_396_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v_snd_391_);
v___x_398_ = v_reuseFailAlloc_417_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v_cache_401_; lean_object* v_zetaDeltaFVarIds_402_; lean_object* v_postponed_403_; lean_object* v_diag_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_415_; 
v___x_399_ = lean_st_ref_put(v_a_330_, v___x_398_);
v___x_400_ = lean_st_ref_take(v_a_332_);
v_cache_401_ = lean_ctor_get(v___x_400_, 1);
v_zetaDeltaFVarIds_402_ = lean_ctor_get(v___x_400_, 2);
v_postponed_403_ = lean_ctor_get(v___x_400_, 3);
v_diag_404_ = lean_ctor_get(v___x_400_, 4);
v_isSharedCheck_415_ = !lean_is_exclusive(v___x_400_);
if (v_isSharedCheck_415_ == 0)
{
lean_object* v_unused_416_; 
v_unused_416_ = lean_ctor_get(v___x_400_, 0);
lean_dec(v_unused_416_);
v___x_406_ = v___x_400_;
v_isShared_407_ = v_isSharedCheck_415_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_diag_404_);
lean_inc(v_postponed_403_);
lean_inc(v_zetaDeltaFVarIds_402_);
lean_inc(v_cache_401_);
lean_dec(v___x_400_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_415_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v___x_409_; 
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 0, v_mctx_379_);
v___x_409_ = v___x_406_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v_mctx_379_);
lean_ctor_set(v_reuseFailAlloc_414_, 1, v_cache_401_);
lean_ctor_set(v_reuseFailAlloc_414_, 2, v_zetaDeltaFVarIds_402_);
lean_ctor_set(v_reuseFailAlloc_414_, 3, v_postponed_403_);
lean_ctor_set(v_reuseFailAlloc_414_, 4, v_diag_404_);
v___x_409_ = v_reuseFailAlloc_414_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_st_ref_put(v_a_332_, v___x_409_);
v___x_411_ = lean_box(0);
lean_inc_ref(v_e_328_);
v___x_412_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_328_, v_p_324_, v_occs_325_, v_pHeadIdx_326_, v_pNumArgs_327_, v_offset_329_, v___x_411_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
if (lean_ptr_tag(v___x_412_) == 0)
{
lean_object* v_a_413_; 
v_a_413_ = lean_ctor_get(v___x_412_, 0);
lean_inc(v_a_413_);
lean_dec_ref_known(v___x_412_, 1);
v___y_337_ = v___y_367_;
v___y_338_ = v_fst_369_;
v_r_339_ = v_a_413_;
v___y_340_ = v_a_330_;
goto v___jp_336_;
}
else
{
lean_dec(v_fst_369_);
lean_dec_ref(v_e_328_);
return v___x_412_;
}
}
}
}
}
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_424_; 
lean_dec_ref(v_mctx_379_);
lean_dec_ref(v_e_328_);
lean_dec_ref(v_p_324_);
v___x_420_ = lean_unsigned_to_nat(1u);
v___x_421_ = lean_nat_add(v_fst_369_, v___x_420_);
lean_dec(v_fst_369_);
v___x_422_ = lean_obj_once(&l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1, &l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1_once, _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v___x_422_);
lean_ctor_set(v___x_371_, 0, v___x_421_);
v___x_424_ = v___x_371_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_421_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v___x_422_);
v___x_424_ = v_reuseFailAlloc_430_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_428_; 
v___x_425_ = lean_st_ref_swap(v_a_330_, v___x_424_);
lean_dec(v___x_425_);
v___x_426_ = l_Lean_mkBVar(v_offset_329_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 0, v___x_426_);
v___x_428_ = v___x_383_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_426_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
}
}
else
{
lean_object* v_a_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_439_; 
lean_dec_ref(v_mctx_379_);
lean_del_object(v___x_371_);
lean_dec(v_fst_369_);
lean_dec(v_offset_329_);
lean_dec_ref(v_e_328_);
lean_dec_ref(v_p_324_);
v_a_432_ = lean_ctor_get(v___x_380_, 0);
v_isSharedCheck_439_ = !lean_is_exclusive(v___x_380_);
if (v_isSharedCheck_439_ == 0)
{
v___x_434_ = v___x_380_;
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_a_432_);
lean_dec(v___x_380_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_439_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v_a_432_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
}
}
}
else
{
lean_object* v___x_440_; lean_object* v___x_441_; 
lean_del_object(v___x_371_);
v___x_440_ = lean_box(0);
lean_inc_ref(v_e_328_);
v___x_441_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_328_, v_p_324_, v_occs_325_, v_pHeadIdx_326_, v_pNumArgs_327_, v_offset_329_, v___x_440_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
if (lean_ptr_tag(v___x_441_) == 0)
{
lean_object* v_a_442_; 
v_a_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc(v_a_442_);
lean_dec_ref_known(v___x_441_, 1);
v___y_337_ = v___y_367_;
v___y_338_ = v_fst_369_;
v_r_339_ = v_a_442_;
v___y_340_ = v_a_330_;
goto v___jp_336_;
}
else
{
lean_dec(v_fst_369_);
lean_dec_ref(v_e_328_);
return v___x_441_;
}
}
}
}
v___jp_445_:
{
lean_object* v___x_447_; 
v___x_447_ = lean_st_ref_get(v_a_330_);
if (v___y_446_ == 0)
{
lean_dec(v___x_447_);
v___y_367_ = v___y_446_;
goto v___jp_366_;
}
else
{
lean_object* v_snd_448_; uint8_t v___x_449_; 
v_snd_448_ = lean_ctor_get(v___x_447_, 1);
lean_inc(v_snd_448_);
lean_dec(v___x_447_);
v___x_449_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(v_snd_448_, v_e_328_);
lean_dec(v_snd_448_);
if (v___x_449_ == 0)
{
v___y_367_ = v___y_446_;
goto v___jp_366_;
}
else
{
lean_object* v___x_450_; 
lean_dec(v_offset_329_);
lean_dec_ref(v_p_324_);
v___x_450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_450_, 0, v_e_328_);
return v___x_450_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___boxed(lean_object* v_p_458_, lean_object* v_occs_459_, lean_object* v_pHeadIdx_460_, lean_object* v_pNumArgs_461_, lean_object* v_e_462_, lean_object* v_offset_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_458_, v_occs_459_, v_pHeadIdx_460_, v_pNumArgs_461_, v_e_462_, v_offset_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
lean_dec(v_a_464_);
lean_dec(v_pNumArgs_461_);
lean_dec(v_pHeadIdx_460_);
lean_dec(v_occs_459_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0___boxed(lean_object* v_e_471_, lean_object* v_p_472_, lean_object* v_occs_473_, lean_object* v_pHeadIdx_474_, lean_object* v_pNumArgs_475_, lean_object* v_offset_476_, lean_object* v_x_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___lam__0(v_e_471_, v_p_472_, v_occs_473_, v_pHeadIdx_474_, v_pNumArgs_475_, v_offset_476_, v_x_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec(v_pNumArgs_475_);
lean_dec(v_pHeadIdx_474_);
lean_dec(v_occs_473_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0(lean_object* v_00_u03b2_485_, lean_object* v_m_486_, lean_object* v_a_487_, lean_object* v_b_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0___redArg(v_m_486_, v_a_487_, v_b_488_);
return v___x_489_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1(lean_object* v_00_u03b2_490_, lean_object* v_m_491_, lean_object* v_a_492_){
_start:
{
uint8_t v___x_493_; 
v___x_493_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___redArg(v_m_491_, v_a_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1___boxed(lean_object* v_00_u03b2_494_, lean_object* v_m_495_, lean_object* v_a_496_){
_start:
{
uint8_t v_res_497_; lean_object* v_r_498_; 
v_res_497_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__1(v_00_u03b2_494_, v_m_495_, v_a_496_);
lean_dec_ref(v_a_496_);
lean_dec_ref(v_m_495_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0(lean_object* v_00_u03b2_499_, lean_object* v_a_500_, lean_object* v_x_501_){
_start:
{
uint8_t v___x_502_; 
v___x_502_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___redArg(v_a_500_, v_x_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_503_, lean_object* v_a_504_, lean_object* v_x_505_){
_start:
{
uint8_t v_res_506_; lean_object* v_r_507_; 
v_res_506_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__0(v_00_u03b2_503_, v_a_504_, v_x_505_);
lean_dec(v_x_505_);
lean_dec_ref(v_a_504_);
v_r_507_ = lean_box(v_res_506_);
return v_r_507_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1(lean_object* v_00_u03b2_508_, lean_object* v_data_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1___redArg(v_data_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_511_, lean_object* v_i_512_, lean_object* v_source_513_, lean_object* v_target_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2___redArg(v_i_512_, v_source_513_, v_target_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_516_, lean_object* v_x_517_, lean_object* v_x_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit_spec__0_spec__1_spec__2_spec__4___redArg(v_x_517_, v_x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(lean_object* v_e_520_, lean_object* v___y_521_){
_start:
{
uint8_t v___x_523_; 
v___x_523_ = l_Lean_Expr_hasMVar(v_e_520_);
if (v___x_523_ == 0)
{
lean_object* v___x_524_; 
v___x_524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_524_, 0, v_e_520_);
return v___x_524_;
}
else
{
lean_object* v___x_525_; lean_object* v_mctx_526_; lean_object* v___x_527_; lean_object* v_fst_528_; lean_object* v_snd_529_; lean_object* v___x_530_; lean_object* v_cache_531_; lean_object* v_zetaDeltaFVarIds_532_; lean_object* v_postponed_533_; lean_object* v_diag_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_543_; 
v___x_525_ = lean_st_ref_get(v___y_521_);
v_mctx_526_ = lean_ctor_get(v___x_525_, 0);
lean_inc_ref(v_mctx_526_);
lean_dec(v___x_525_);
v___x_527_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_520_, v_mctx_526_);
v_fst_528_ = lean_ctor_get(v___x_527_, 0);
lean_inc(v_fst_528_);
v_snd_529_ = lean_ctor_get(v___x_527_, 1);
lean_inc(v_snd_529_);
lean_dec_ref(v___x_527_);
v___x_530_ = lean_st_ref_take(v___y_521_);
v_cache_531_ = lean_ctor_get(v___x_530_, 1);
v_zetaDeltaFVarIds_532_ = lean_ctor_get(v___x_530_, 2);
v_postponed_533_ = lean_ctor_get(v___x_530_, 3);
v_diag_534_ = lean_ctor_get(v___x_530_, 4);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_530_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; 
v_unused_544_ = lean_ctor_get(v___x_530_, 0);
lean_dec(v_unused_544_);
v___x_536_ = v___x_530_;
v_isShared_537_ = v_isSharedCheck_543_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_diag_534_);
lean_inc(v_postponed_533_);
lean_inc(v_zetaDeltaFVarIds_532_);
lean_inc(v_cache_531_);
lean_dec(v___x_530_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_543_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_539_; 
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 0, v_snd_529_);
v___x_539_ = v___x_536_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_snd_529_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_cache_531_);
lean_ctor_set(v_reuseFailAlloc_542_, 2, v_zetaDeltaFVarIds_532_);
lean_ctor_set(v_reuseFailAlloc_542_, 3, v_postponed_533_);
lean_ctor_set(v_reuseFailAlloc_542_, 4, v_diag_534_);
v___x_539_ = v_reuseFailAlloc_542_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = lean_st_ref_put(v___y_521_, v___x_539_);
v___x_541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_541_, 0, v_fst_528_);
return v___x_541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg___boxed(lean_object* v_e_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
lean_object* v_res_548_; 
v_res_548_ = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(v_e_545_, v___y_546_);
lean_dec(v___y_546_);
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0(lean_object* v_e_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(v_e_549_, v___y_551_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___boxed(lean_object* v_e_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0(v_e_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
return v_res_562_;
}
}
static lean_object* _init_l_Lean_Meta_kabstract___closed__0(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_563_ = lean_obj_once(&l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1, &l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1_once, _init_l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit___closed__1);
v___x_564_ = lean_unsigned_to_nat(1u);
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
lean_ctor_set(v___x_565_, 1, v___x_563_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_kabstract(lean_object* v_e_566_, lean_object* v_p_567_, lean_object* v_occs_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_){
_start:
{
lean_object* v___x_574_; lean_object* v_a_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_605_; 
v___x_574_ = l_Lean_instantiateMVars___at___00Lean_Meta_kabstract_spec__0___redArg(v_e_566_, v_a_570_);
v_a_575_ = lean_ctor_get(v___x_574_, 0);
v_isSharedCheck_605_ = !lean_is_exclusive(v___x_574_);
if (v_isSharedCheck_605_ == 0)
{
v___x_577_ = v___x_574_;
v_isShared_578_ = v_isSharedCheck_605_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_a_575_);
lean_dec(v___x_574_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_605_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
uint8_t v___x_595_; 
v___x_595_ = l_Lean_Expr_isFVar(v_p_567_);
if (v___x_595_ == 0)
{
lean_del_object(v___x_577_);
goto v___jp_579_;
}
else
{
lean_object* v___x_596_; uint8_t v___x_597_; 
v___x_596_ = lean_box(0);
lean_inc(v_occs_568_);
v___x_597_ = l_Lean_Meta_instBEqOccurrences_beq(v_occs_568_, v___x_596_);
if (v___x_597_ == 0)
{
lean_del_object(v___x_577_);
goto v___jp_579_;
}
else
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_603_; 
lean_dec(v_occs_568_);
v___x_598_ = lean_unsigned_to_nat(1u);
v___x_599_ = lean_mk_empty_array_with_capacity(v___x_598_);
v___x_600_ = lean_array_push(v___x_599_, v_p_567_);
v___x_601_ = lean_expr_abstract(v_a_575_, v___x_600_);
lean_dec_ref(v___x_600_);
lean_dec(v_a_575_);
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 0, v___x_601_);
v___x_603_ = v___x_577_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v___x_601_);
v___x_603_ = v_reuseFailAlloc_604_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
return v___x_603_;
}
}
}
v___jp_579_:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
lean_inc_ref(v_p_567_);
v___x_580_ = l_Lean_Expr_toHeadIndex(v_p_567_);
v___x_581_ = l_Lean_Expr_headNumArgs(v_p_567_);
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_obj_once(&l_Lean_Meta_kabstract___closed__0, &l_Lean_Meta_kabstract___closed__0_once, _init_l_Lean_Meta_kabstract___closed__0);
v___x_584_ = lean_st_mk_ref(v___x_583_);
v___x_585_ = l___private_Lean_Meta_KAbstract_0__Lean_Meta_kabstract_visit(v_p_567_, v_occs_568_, v___x_580_, v___x_581_, v_a_575_, v___x_582_, v___x_584_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
lean_dec(v___x_581_);
lean_dec(v___x_580_);
lean_dec(v_occs_568_);
if (lean_ptr_tag(v___x_585_) == 0)
{
lean_object* v_a_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_594_; 
v_a_586_ = lean_ctor_get(v___x_585_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_594_ == 0)
{
v___x_588_ = v___x_585_;
v_isShared_589_ = v_isSharedCheck_594_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_a_586_);
lean_dec(v___x_585_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_594_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; lean_object* v___x_592_; 
v___x_590_ = lean_st_ref_get(v___x_584_);
lean_dec(v___x_584_);
lean_dec(v___x_590_);
if (v_isShared_589_ == 0)
{
v___x_592_ = v___x_588_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_a_586_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
else
{
lean_dec(v___x_584_);
return v___x_585_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_kabstract___boxed(lean_object* v_e_606_, lean_object* v_p_607_, lean_object* v_occs_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Lean_Meta_kabstract(v_e_606_, v_p_607_, v_occs_608_, v_a_609_, v_a_610_, v_a_611_, v_a_612_);
lean_dec(v_a_612_);
lean_dec_ref(v_a_611_);
lean_dec(v_a_610_);
lean_dec_ref(v_a_609_);
return v_res_614_;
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
