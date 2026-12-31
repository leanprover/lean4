// Lean compiler output
// Module: Lean.Util.CollectLooseBVars
// Imports: public import Lean.Expr import Init.Data.Range.Polymorphic.Iterators import Init.Data.Range.Polymorphic.Nat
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_CollectLooseBVars_main(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_collectLooseBVars___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_collectLooseBVars___closed__0;
static lean_once_cell_t l_Lean_Expr_collectLooseBVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_collectLooseBVars___closed__1;
static lean_once_cell_t l_Lean_Expr_collectLooseBVars___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_collectLooseBVars___closed__2;
static lean_once_cell_t l_Lean_Expr_collectLooseBVars___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_collectLooseBVars___closed__3;
static lean_once_cell_t l_Lean_Expr_collectLooseBVars___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_collectLooseBVars___closed__4;
LEAN_EXPORT lean_object* l_Lean_Expr_collectLooseBVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarMask(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarMask___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; lean_object* v_fst_6_; lean_object* v_snd_7_; lean_object* v_fst_8_; lean_object* v_snd_9_; uint8_t v___x_10_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v_fst_6_ = lean_ctor_get(v_key_4_, 0);
v_snd_7_ = lean_ctor_get(v_key_4_, 1);
v_fst_8_ = lean_ctor_get(v_a_1_, 0);
v_snd_9_ = lean_ctor_get(v_a_1_, 1);
v___x_10_ = lean_nat_dec_eq(v_fst_6_, v_fst_8_);
if (v___x_10_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
uint8_t v___x_12_; 
v___x_12_ = lean_expr_eqv(v_snd_7_, v_snd_9_);
if (v___x_12_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_12_;
}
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg___boxed(lean_object* v_a_14_, lean_object* v_x_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg(v_a_14_, v_x_15_);
lean_dec(v_x_15_);
lean_dec_ref(v_a_14_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg(lean_object* v_m_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_buckets_20_; lean_object* v_fst_21_; lean_object* v_snd_22_; lean_object* v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v_fold_29_; uint64_t v___x_30_; uint64_t v___x_31_; uint64_t v___x_32_; size_t v___x_33_; size_t v___x_34_; size_t v___x_35_; size_t v___x_36_; size_t v___x_37_; lean_object* v___x_38_; uint8_t v___x_39_; 
v_buckets_20_ = lean_ctor_get(v_m_18_, 1);
v_fst_21_ = lean_ctor_get(v_a_19_, 0);
v_snd_22_ = lean_ctor_get(v_a_19_, 1);
v___x_23_ = lean_array_get_size(v_buckets_20_);
v___x_24_ = lean_uint64_of_nat(v_fst_21_);
v___x_25_ = l_Lean_Expr_hash(v_snd_22_);
v___x_26_ = lean_uint64_mix_hash(v___x_24_, v___x_25_);
v___x_27_ = 32ULL;
v___x_28_ = lean_uint64_shift_right(v___x_26_, v___x_27_);
v_fold_29_ = lean_uint64_xor(v___x_26_, v___x_28_);
v___x_30_ = 16ULL;
v___x_31_ = lean_uint64_shift_right(v_fold_29_, v___x_30_);
v___x_32_ = lean_uint64_xor(v_fold_29_, v___x_31_);
v___x_33_ = lean_uint64_to_usize(v___x_32_);
v___x_34_ = lean_usize_of_nat(v___x_23_);
v___x_35_ = ((size_t)1ULL);
v___x_36_ = lean_usize_sub(v___x_34_, v___x_35_);
v___x_37_ = lean_usize_land(v___x_33_, v___x_36_);
v___x_38_ = lean_array_uget_borrowed(v_buckets_20_, v___x_37_);
v___x_39_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg(v_a_19_, v___x_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg___boxed(lean_object* v_m_40_, lean_object* v_a_41_){
_start:
{
uint8_t v_res_42_; lean_object* v_r_43_; 
v_res_42_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg(v_m_40_, v_a_41_);
lean_dec_ref(v_a_41_);
lean_dec_ref(v_m_40_);
v_r_43_ = lean_box(v_res_42_);
return v_r_43_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_44_, lean_object* v_x_45_){
_start:
{
if (!lean_is_scalar(v_x_45_))
{
lean_object* v_key_46_; lean_object* v_value_47_; lean_object* v_tail_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_75_; 
v_key_46_ = lean_ctor_get(v_x_45_, 0);
v_value_47_ = lean_ctor_get(v_x_45_, 1);
v_tail_48_ = lean_ctor_get(v_x_45_, 2);
v_isSharedCheck_75_ = !lean_is_exclusive(v_x_45_);
if (v_isSharedCheck_75_ == 0)
{
v___x_50_ = v_x_45_;
v_isShared_51_ = v_isSharedCheck_75_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_tail_48_);
lean_inc(v_value_47_);
lean_inc(v_key_46_);
lean_dec(v_x_45_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_75_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v_fst_52_; lean_object* v_snd_53_; lean_object* v___x_54_; uint64_t v___x_55_; uint64_t v___x_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v_fold_60_; uint64_t v___x_61_; uint64_t v___x_62_; uint64_t v___x_63_; size_t v___x_64_; size_t v___x_65_; size_t v___x_66_; size_t v___x_67_; size_t v___x_68_; lean_object* v___x_69_; lean_object* v___x_71_; 
v_fst_52_ = lean_ctor_get(v_key_46_, 0);
v_snd_53_ = lean_ctor_get(v_key_46_, 1);
v___x_54_ = lean_array_get_size(v_x_44_);
v___x_55_ = lean_uint64_of_nat(v_fst_52_);
v___x_56_ = l_Lean_Expr_hash(v_snd_53_);
v___x_57_ = lean_uint64_mix_hash(v___x_55_, v___x_56_);
v___x_58_ = 32ULL;
v___x_59_ = lean_uint64_shift_right(v___x_57_, v___x_58_);
v_fold_60_ = lean_uint64_xor(v___x_57_, v___x_59_);
v___x_61_ = 16ULL;
v___x_62_ = lean_uint64_shift_right(v_fold_60_, v___x_61_);
v___x_63_ = lean_uint64_xor(v_fold_60_, v___x_62_);
v___x_64_ = lean_uint64_to_usize(v___x_63_);
v___x_65_ = lean_usize_of_nat(v___x_54_);
v___x_66_ = ((size_t)1ULL);
v___x_67_ = lean_usize_sub(v___x_65_, v___x_66_);
v___x_68_ = lean_usize_land(v___x_64_, v___x_67_);
v___x_69_ = lean_array_uget_borrowed(v_x_44_, v___x_68_);
lean_inc(v___x_69_);
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 2, v___x_69_);
v___x_71_ = v___x_50_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v_key_46_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_value_47_);
lean_ctor_set(v_reuseFailAlloc_74_, 2, v___x_69_);
v___x_71_ = v_reuseFailAlloc_74_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
lean_object* v___x_72_; 
v___x_72_ = lean_array_uset(v_x_44_, v___x_68_, v___x_71_);
v_x_44_ = v___x_72_;
v_x_45_ = v_tail_48_;
goto _start;
}
}
}
else
{
return v_x_44_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3___redArg(lean_object* v_i_76_, lean_object* v_source_77_, lean_object* v_target_78_){
_start:
{
lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_79_ = lean_array_get_size(v_source_77_);
v___x_80_ = lean_nat_dec_lt(v_i_76_, v___x_79_);
if (v___x_80_ == 0)
{
lean_dec_ref(v_source_77_);
lean_dec(v_i_76_);
return v_target_78_;
}
else
{
lean_object* v_xs_81_; lean_object* v_es_82_; lean_object* v___x_83_; lean_object* v_source_84_; lean_object* v_target_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v_xs_81_ = lean_ensure_exclusive_array(v_source_77_);
v_es_82_ = lean_array_fget_borrowed(v_xs_81_, v_i_76_);
v___x_83_ = lean_box(0);
v_source_84_ = lean_array_fset_exclusive_no_dec(v_xs_81_, v_i_76_, v___x_83_);
v_target_85_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3_spec__5___redArg(v_target_78_, v_es_82_);
v___x_86_ = lean_unsigned_to_nat(1u);
v___x_87_ = lean_nat_add(v_i_76_, v___x_86_);
lean_dec(v_i_76_);
v_i_76_ = v___x_87_;
v_source_77_ = v_source_84_;
v_target_78_ = v_target_85_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2___redArg(lean_object* v_data_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v_nbuckets_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_90_ = lean_array_get_size(v_data_89_);
v___x_91_ = lean_unsigned_to_nat(2u);
v_nbuckets_92_ = lean_nat_mul(v___x_90_, v___x_91_);
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = lean_box(0);
v___x_95_ = lean_mk_array(v_nbuckets_92_, v___x_94_);
v___x_96_ = lean_array_propagate_mark(v_data_89_, v___x_95_);
v___x_97_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3___redArg(v___x_93_, v_data_89_, v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1___redArg(lean_object* v_m_98_, lean_object* v_a_99_, lean_object* v_b_100_){
_start:
{
lean_object* v_size_101_; lean_object* v_buckets_102_; lean_object* v_fst_103_; lean_object* v_snd_104_; lean_object* v___x_105_; uint64_t v___x_106_; uint64_t v___x_107_; uint64_t v___x_108_; uint64_t v___x_109_; uint64_t v___x_110_; uint64_t v_fold_111_; uint64_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; size_t v___x_119_; lean_object* v_bkt_120_; uint8_t v___x_121_; 
v_size_101_ = lean_ctor_get(v_m_98_, 0);
v_buckets_102_ = lean_ctor_get(v_m_98_, 1);
v_fst_103_ = lean_ctor_get(v_a_99_, 0);
v_snd_104_ = lean_ctor_get(v_a_99_, 1);
v___x_105_ = lean_array_get_size(v_buckets_102_);
v___x_106_ = lean_uint64_of_nat(v_fst_103_);
v___x_107_ = l_Lean_Expr_hash(v_snd_104_);
v___x_108_ = lean_uint64_mix_hash(v___x_106_, v___x_107_);
v___x_109_ = 32ULL;
v___x_110_ = lean_uint64_shift_right(v___x_108_, v___x_109_);
v_fold_111_ = lean_uint64_xor(v___x_108_, v___x_110_);
v___x_112_ = 16ULL;
v___x_113_ = lean_uint64_shift_right(v_fold_111_, v___x_112_);
v___x_114_ = lean_uint64_xor(v_fold_111_, v___x_113_);
v___x_115_ = lean_uint64_to_usize(v___x_114_);
v___x_116_ = lean_usize_of_nat(v___x_105_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_sub(v___x_116_, v___x_117_);
v___x_119_ = lean_usize_land(v___x_115_, v___x_118_);
v_bkt_120_ = lean_array_uget_borrowed(v_buckets_102_, v___x_119_);
v___x_121_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg(v_a_99_, v_bkt_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_142_; 
lean_inc_ref(v_buckets_102_);
lean_inc(v_size_101_);
v_isSharedCheck_142_ = !lean_is_exclusive(v_m_98_);
if (v_isSharedCheck_142_ == 0)
{
lean_object* v_unused_143_; lean_object* v_unused_144_; 
v_unused_143_ = lean_ctor_get(v_m_98_, 1);
lean_dec(v_unused_143_);
v_unused_144_ = lean_ctor_get(v_m_98_, 0);
lean_dec(v_unused_144_);
v___x_123_ = v_m_98_;
v_isShared_124_ = v_isSharedCheck_142_;
goto v_resetjp_122_;
}
else
{
lean_dec(v_m_98_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_142_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_125_; lean_object* v_size_x27_126_; lean_object* v___x_127_; lean_object* v_buckets_x27_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_125_ = lean_unsigned_to_nat(1u);
v_size_x27_126_ = lean_nat_add(v_size_101_, v___x_125_);
lean_dec(v_size_101_);
lean_inc(v_bkt_120_);
v___x_127_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_127_, 0, v_a_99_);
lean_ctor_set(v___x_127_, 1, v_b_100_);
lean_ctor_set(v___x_127_, 2, v_bkt_120_);
v_buckets_x27_128_ = lean_array_uset(v_buckets_102_, v___x_119_, v___x_127_);
v___x_129_ = lean_unsigned_to_nat(4u);
v___x_130_ = lean_nat_mul(v_size_x27_126_, v___x_129_);
v___x_131_ = lean_unsigned_to_nat(3u);
v___x_132_ = lean_nat_div(v___x_130_, v___x_131_);
lean_dec(v___x_130_);
v___x_133_ = lean_array_get_size(v_buckets_x27_128_);
v___x_134_ = lean_nat_dec_le(v___x_132_, v___x_133_);
lean_dec(v___x_132_);
if (v___x_134_ == 0)
{
lean_object* v_val_135_; lean_object* v___x_137_; 
v_val_135_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2___redArg(v_buckets_x27_128_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v_val_135_);
lean_ctor_set(v___x_123_, 0, v_size_x27_126_);
v___x_137_ = v___x_123_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_size_x27_126_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v_val_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
else
{
lean_object* v___x_140_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v_buckets_x27_128_);
lean_ctor_set(v___x_123_, 0, v_size_x27_126_);
v___x_140_ = v___x_123_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v_size_x27_126_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v_buckets_x27_128_);
v___x_140_ = v_reuseFailAlloc_141_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
return v___x_140_;
}
}
}
}
else
{
lean_dec(v_b_100_);
lean_dec_ref(v_a_99_);
return v_m_98_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7_spec__9___redArg(lean_object* v_x_145_, lean_object* v_x_146_){
_start:
{
if (!lean_is_scalar(v_x_146_))
{
lean_object* v_key_147_; lean_object* v_value_148_; lean_object* v_tail_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_172_; 
v_key_147_ = lean_ctor_get(v_x_146_, 0);
v_value_148_ = lean_ctor_get(v_x_146_, 1);
v_tail_149_ = lean_ctor_get(v_x_146_, 2);
v_isSharedCheck_172_ = !lean_is_exclusive(v_x_146_);
if (v_isSharedCheck_172_ == 0)
{
v___x_151_ = v_x_146_;
v_isShared_152_ = v_isSharedCheck_172_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_tail_149_);
lean_inc(v_value_148_);
lean_inc(v_key_147_);
lean_dec(v_x_146_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_172_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_153_; uint64_t v___x_154_; uint64_t v___x_155_; uint64_t v___x_156_; uint64_t v_fold_157_; uint64_t v___x_158_; uint64_t v___x_159_; uint64_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; size_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_153_ = lean_array_get_size(v_x_145_);
v___x_154_ = lean_uint64_of_nat(v_key_147_);
v___x_155_ = 32ULL;
v___x_156_ = lean_uint64_shift_right(v___x_154_, v___x_155_);
v_fold_157_ = lean_uint64_xor(v___x_154_, v___x_156_);
v___x_158_ = 16ULL;
v___x_159_ = lean_uint64_shift_right(v_fold_157_, v___x_158_);
v___x_160_ = lean_uint64_xor(v_fold_157_, v___x_159_);
v___x_161_ = lean_uint64_to_usize(v___x_160_);
v___x_162_ = lean_usize_of_nat(v___x_153_);
v___x_163_ = ((size_t)1ULL);
v___x_164_ = lean_usize_sub(v___x_162_, v___x_163_);
v___x_165_ = lean_usize_land(v___x_161_, v___x_164_);
v___x_166_ = lean_array_uget_borrowed(v_x_145_, v___x_165_);
lean_inc(v___x_166_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 2, v___x_166_);
v___x_168_ = v___x_151_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v_key_147_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_value_148_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v___x_166_);
v___x_168_ = v_reuseFailAlloc_171_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; 
v___x_169_ = lean_array_uset(v_x_145_, v___x_165_, v___x_168_);
v_x_145_ = v___x_169_;
v_x_146_ = v_tail_149_;
goto _start;
}
}
}
else
{
return v_x_145_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7___redArg(lean_object* v_i_173_, lean_object* v_source_174_, lean_object* v_target_175_){
_start:
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = lean_array_get_size(v_source_174_);
v___x_177_ = lean_nat_dec_lt(v_i_173_, v___x_176_);
if (v___x_177_ == 0)
{
lean_dec_ref(v_source_174_);
lean_dec(v_i_173_);
return v_target_175_;
}
else
{
lean_object* v_xs_178_; lean_object* v_es_179_; lean_object* v___x_180_; lean_object* v_source_181_; lean_object* v_target_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v_xs_178_ = lean_ensure_exclusive_array(v_source_174_);
v_es_179_ = lean_array_fget_borrowed(v_xs_178_, v_i_173_);
v___x_180_ = lean_box(0);
v_source_181_ = lean_array_fset_exclusive_no_dec(v_xs_178_, v_i_173_, v___x_180_);
v_target_182_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7_spec__9___redArg(v_target_175_, v_es_179_);
v___x_183_ = lean_unsigned_to_nat(1u);
v___x_184_ = lean_nat_add(v_i_173_, v___x_183_);
lean_dec(v_i_173_);
v_i_173_ = v___x_184_;
v_source_174_ = v_source_181_;
v_target_175_ = v_target_182_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5___redArg(lean_object* v_data_186_){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v_nbuckets_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_187_ = lean_array_get_size(v_data_186_);
v___x_188_ = lean_unsigned_to_nat(2u);
v_nbuckets_189_ = lean_nat_mul(v___x_187_, v___x_188_);
v___x_190_ = lean_unsigned_to_nat(0u);
v___x_191_ = lean_box(0);
v___x_192_ = lean_mk_array(v_nbuckets_189_, v___x_191_);
v___x_193_ = lean_array_propagate_mark(v_data_186_, v___x_192_);
v___x_194_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7___redArg(v___x_190_, v_data_186_, v___x_193_);
return v___x_194_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg(lean_object* v_a_195_, lean_object* v_x_196_){
_start:
{
if (!lean_is_scalar(v_x_196_))
{
lean_object* v_key_198_; lean_object* v_tail_199_; uint8_t v___x_200_; 
v_key_198_ = lean_ctor_get(v_x_196_, 0);
v_tail_199_ = lean_ctor_get(v_x_196_, 2);
v___x_200_ = lean_nat_dec_eq(v_key_198_, v_a_195_);
if (v___x_200_ == 0)
{
v_x_196_ = v_tail_199_;
goto _start;
}
else
{
return v___x_200_;
}
}
else
{
uint8_t v___x_197_; 
v___x_197_ = 0;
return v___x_197_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg___boxed(lean_object* v_a_202_, lean_object* v_x_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg(v_a_202_, v_x_203_);
lean_dec(v_x_203_);
lean_dec(v_a_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2___redArg(lean_object* v_m_206_, lean_object* v_a_207_, lean_object* v_b_208_){
_start:
{
lean_object* v_size_209_; lean_object* v_buckets_210_; lean_object* v___x_211_; uint64_t v___x_212_; uint64_t v___x_213_; uint64_t v___x_214_; uint64_t v_fold_215_; uint64_t v___x_216_; uint64_t v___x_217_; uint64_t v___x_218_; size_t v___x_219_; size_t v___x_220_; size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; lean_object* v_bkt_224_; uint8_t v___x_225_; 
v_size_209_ = lean_ctor_get(v_m_206_, 0);
v_buckets_210_ = lean_ctor_get(v_m_206_, 1);
v___x_211_ = lean_array_get_size(v_buckets_210_);
v___x_212_ = lean_uint64_of_nat(v_a_207_);
v___x_213_ = 32ULL;
v___x_214_ = lean_uint64_shift_right(v___x_212_, v___x_213_);
v_fold_215_ = lean_uint64_xor(v___x_212_, v___x_214_);
v___x_216_ = 16ULL;
v___x_217_ = lean_uint64_shift_right(v_fold_215_, v___x_216_);
v___x_218_ = lean_uint64_xor(v_fold_215_, v___x_217_);
v___x_219_ = lean_uint64_to_usize(v___x_218_);
v___x_220_ = lean_usize_of_nat(v___x_211_);
v___x_221_ = ((size_t)1ULL);
v___x_222_ = lean_usize_sub(v___x_220_, v___x_221_);
v___x_223_ = lean_usize_land(v___x_219_, v___x_222_);
v_bkt_224_ = lean_array_uget_borrowed(v_buckets_210_, v___x_223_);
v___x_225_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg(v_a_207_, v_bkt_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_246_; 
lean_inc_ref(v_buckets_210_);
lean_inc(v_size_209_);
v_isSharedCheck_246_ = !lean_is_exclusive(v_m_206_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; lean_object* v_unused_248_; 
v_unused_247_ = lean_ctor_get(v_m_206_, 1);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_m_206_, 0);
lean_dec(v_unused_248_);
v___x_227_ = v_m_206_;
v_isShared_228_ = v_isSharedCheck_246_;
goto v_resetjp_226_;
}
else
{
lean_dec(v_m_206_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_246_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v___x_229_; lean_object* v_size_x27_230_; lean_object* v___x_231_; lean_object* v_buckets_x27_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_229_ = lean_unsigned_to_nat(1u);
v_size_x27_230_ = lean_nat_add(v_size_209_, v___x_229_);
lean_dec(v_size_209_);
lean_inc(v_bkt_224_);
v___x_231_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_231_, 0, v_a_207_);
lean_ctor_set(v___x_231_, 1, v_b_208_);
lean_ctor_set(v___x_231_, 2, v_bkt_224_);
v_buckets_x27_232_ = lean_array_uset(v_buckets_210_, v___x_223_, v___x_231_);
v___x_233_ = lean_unsigned_to_nat(4u);
v___x_234_ = lean_nat_mul(v_size_x27_230_, v___x_233_);
v___x_235_ = lean_unsigned_to_nat(3u);
v___x_236_ = lean_nat_div(v___x_234_, v___x_235_);
lean_dec(v___x_234_);
v___x_237_ = lean_array_get_size(v_buckets_x27_232_);
v___x_238_ = lean_nat_dec_le(v___x_236_, v___x_237_);
lean_dec(v___x_236_);
if (v___x_238_ == 0)
{
lean_object* v_val_239_; lean_object* v___x_241_; 
v_val_239_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5___redArg(v_buckets_x27_232_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 1, v_val_239_);
lean_ctor_set(v___x_227_, 0, v_size_x27_230_);
v___x_241_ = v___x_227_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_size_x27_230_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_val_239_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
else
{
lean_object* v___x_244_; 
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 1, v_buckets_x27_232_);
lean_ctor_set(v___x_227_, 0, v_size_x27_230_);
v___x_244_ = v___x_227_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_size_x27_230_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_buckets_x27_232_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
}
else
{
lean_dec(v_b_208_);
lean_dec(v_a_207_);
return v_m_206_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_CollectLooseBVars_main(lean_object* v_e_249_, lean_object* v_offset_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_t_253_; lean_object* v_b_254_; lean_object* v___y_255_; lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_261_ = l_Lean_Expr_looseBVarRange(v_e_249_);
v___x_262_ = lean_nat_dec_lt(v_offset_250_, v___x_261_);
lean_dec(v___x_261_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; lean_object* v___x_264_; 
lean_dec(v_offset_250_);
lean_dec_ref(v_e_249_);
v___x_263_ = lean_box(0);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v___x_263_);
lean_ctor_set(v___x_264_, 1, v_a_251_);
return v___x_264_;
}
else
{
lean_object* v_visited_265_; lean_object* v_bvars_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v_visited_265_ = lean_ctor_get(v_a_251_, 0);
v_bvars_266_ = lean_ctor_get(v_a_251_, 1);
lean_inc_ref(v_e_249_);
lean_inc(v_offset_250_);
v___x_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_267_, 0, v_offset_250_);
lean_ctor_set(v___x_267_, 1, v_e_249_);
v___x_268_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg(v_visited_265_, v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_270_; uint8_t v_isShared_271_; uint8_t v_isSharedCheck_306_; 
lean_inc_ref(v_bvars_266_);
lean_inc_ref(v_visited_265_);
v_isSharedCheck_306_ = !lean_is_exclusive(v_a_251_);
if (v_isSharedCheck_306_ == 0)
{
lean_object* v_unused_307_; lean_object* v_unused_308_; 
v_unused_307_ = lean_ctor_get(v_a_251_, 1);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_a_251_, 0);
lean_dec(v_unused_308_);
v___x_270_ = v_a_251_;
v_isShared_271_ = v_isSharedCheck_306_;
goto v_resetjp_269_;
}
else
{
lean_dec(v_a_251_);
v___x_270_ = lean_box(0);
v_isShared_271_ = v_isSharedCheck_306_;
goto v_resetjp_269_;
}
v_resetjp_269_:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_272_ = lean_box(0);
v___x_273_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1___redArg(v_visited_265_, v___x_267_, v___x_272_);
lean_inc_ref(v_bvars_266_);
lean_inc_ref(v___x_273_);
if (v_isShared_271_ == 0)
{
lean_ctor_set(v___x_270_, 0, v___x_273_);
v___x_275_ = v___x_270_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_bvars_266_);
v___x_275_ = v_reuseFailAlloc_305_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
switch(lean_ptr_tag(v_e_249_))
{
case 0:
{
lean_object* v_deBruijnIndex_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
lean_dec_ref(v___x_275_);
v_deBruijnIndex_276_ = lean_ctor_get(v_e_249_, 0);
lean_inc(v_deBruijnIndex_276_);
lean_dec_ref_known(v_e_249_, 1);
v___x_277_ = lean_nat_sub(v_deBruijnIndex_276_, v_offset_250_);
lean_dec(v_offset_250_);
lean_dec(v_deBruijnIndex_276_);
v___x_278_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2___redArg(v_bvars_266_, v___x_277_, v___x_272_);
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_273_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_272_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
return v___x_280_;
}
case 5:
{
lean_object* v_fn_281_; lean_object* v_arg_282_; lean_object* v___x_283_; lean_object* v_snd_284_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
v_fn_281_ = lean_ctor_get(v_e_249_, 0);
lean_inc_ref(v_fn_281_);
v_arg_282_ = lean_ctor_get(v_e_249_, 1);
lean_inc_ref(v_arg_282_);
lean_dec_ref_known(v_e_249_, 2);
lean_inc(v_offset_250_);
v___x_283_ = l_Lean_Expr_CollectLooseBVars_main(v_fn_281_, v_offset_250_, v___x_275_);
v_snd_284_ = lean_ctor_get(v___x_283_, 1);
lean_inc(v_snd_284_);
lean_dec_ref(v___x_283_);
v_e_249_ = v_arg_282_;
v_a_251_ = v_snd_284_;
goto _start;
}
case 6:
{
lean_object* v_binderType_286_; lean_object* v_body_287_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
v_binderType_286_ = lean_ctor_get(v_e_249_, 1);
lean_inc_ref(v_binderType_286_);
v_body_287_ = lean_ctor_get(v_e_249_, 2);
lean_inc_ref(v_body_287_);
lean_dec_ref_known(v_e_249_, 3);
v_t_253_ = v_binderType_286_;
v_b_254_ = v_body_287_;
v___y_255_ = v___x_275_;
goto v___jp_252_;
}
case 7:
{
lean_object* v_binderType_288_; lean_object* v_body_289_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
v_binderType_288_ = lean_ctor_get(v_e_249_, 1);
lean_inc_ref(v_binderType_288_);
v_body_289_ = lean_ctor_get(v_e_249_, 2);
lean_inc_ref(v_body_289_);
lean_dec_ref_known(v_e_249_, 3);
v_t_253_ = v_binderType_288_;
v_b_254_ = v_body_289_;
v___y_255_ = v___x_275_;
goto v___jp_252_;
}
case 8:
{
lean_object* v_type_290_; lean_object* v_value_291_; lean_object* v_body_292_; lean_object* v___x_293_; lean_object* v_snd_294_; lean_object* v___x_295_; lean_object* v_snd_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
v_type_290_ = lean_ctor_get(v_e_249_, 1);
lean_inc_ref(v_type_290_);
v_value_291_ = lean_ctor_get(v_e_249_, 2);
lean_inc_ref(v_value_291_);
v_body_292_ = lean_ctor_get(v_e_249_, 3);
lean_inc_ref(v_body_292_);
lean_dec_ref_known(v_e_249_, 4);
lean_inc_n(v_offset_250_, 2);
v___x_293_ = l_Lean_Expr_CollectLooseBVars_main(v_type_290_, v_offset_250_, v___x_275_);
v_snd_294_ = lean_ctor_get(v___x_293_, 1);
lean_inc(v_snd_294_);
lean_dec_ref(v___x_293_);
v___x_295_ = l_Lean_Expr_CollectLooseBVars_main(v_value_291_, v_offset_250_, v_snd_294_);
v_snd_296_ = lean_ctor_get(v___x_295_, 1);
lean_inc(v_snd_296_);
lean_dec_ref(v___x_295_);
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v_offset_250_, v___x_297_);
lean_dec(v_offset_250_);
v_e_249_ = v_body_292_;
v_offset_250_ = v___x_298_;
v_a_251_ = v_snd_296_;
goto _start;
}
case 10:
{
lean_object* v_expr_300_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
v_expr_300_ = lean_ctor_get(v_e_249_, 1);
lean_inc_ref(v_expr_300_);
lean_dec_ref_known(v_e_249_, 2);
v_e_249_ = v_expr_300_;
v_a_251_ = v___x_275_;
goto _start;
}
case 11:
{
lean_object* v_struct_302_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
v_struct_302_ = lean_ctor_get(v_e_249_, 2);
lean_inc_ref(v_struct_302_);
lean_dec_ref_known(v_e_249_, 3);
v_e_249_ = v_struct_302_;
v_a_251_ = v___x_275_;
goto _start;
}
default: 
{
lean_object* v___x_304_; 
lean_dec_ref(v___x_273_);
lean_dec_ref(v_bvars_266_);
lean_dec(v_offset_250_);
lean_dec_ref(v_e_249_);
v___x_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_272_);
lean_ctor_set(v___x_304_, 1, v___x_275_);
return v___x_304_;
}
}
}
}
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; 
lean_dec_ref_known(v___x_267_, 2);
lean_dec(v_offset_250_);
lean_dec_ref(v_e_249_);
v___x_309_ = lean_box(0);
v___x_310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_310_, 0, v___x_309_);
lean_ctor_set(v___x_310_, 1, v_a_251_);
return v___x_310_;
}
}
v___jp_252_:
{
lean_object* v___x_256_; lean_object* v_snd_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
lean_inc(v_offset_250_);
v___x_256_ = l_Lean_Expr_CollectLooseBVars_main(v_t_253_, v_offset_250_, v___y_255_);
v_snd_257_ = lean_ctor_get(v___x_256_, 1);
lean_inc(v_snd_257_);
lean_dec_ref(v___x_256_);
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = lean_nat_add(v_offset_250_, v___x_258_);
lean_dec(v_offset_250_);
v_e_249_ = v_b_254_;
v_offset_250_ = v___x_259_;
v_a_251_ = v_snd_257_;
goto _start;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0(lean_object* v_00_u03b2_311_, lean_object* v_m_312_, lean_object* v_a_313_){
_start:
{
uint8_t v___x_314_; 
v___x_314_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___redArg(v_m_312_, v_a_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0___boxed(lean_object* v_00_u03b2_315_, lean_object* v_m_316_, lean_object* v_a_317_){
_start:
{
uint8_t v_res_318_; lean_object* v_r_319_; 
v_res_318_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0(v_00_u03b2_315_, v_m_316_, v_a_317_);
lean_dec_ref(v_a_317_);
lean_dec_ref(v_m_316_);
v_r_319_ = lean_box(v_res_318_);
return v_r_319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1(lean_object* v_00_u03b2_320_, lean_object* v_m_321_, lean_object* v_a_322_, lean_object* v_b_323_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1___redArg(v_m_321_, v_a_322_, v_b_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2(lean_object* v_00_u03b2_325_, lean_object* v_m_326_, lean_object* v_a_327_, lean_object* v_b_328_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2___redArg(v_m_326_, v_a_327_, v_b_328_);
return v___x_329_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0(lean_object* v_00_u03b2_330_, lean_object* v_a_331_, lean_object* v_x_332_){
_start:
{
uint8_t v___x_333_; 
v___x_333_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___redArg(v_a_331_, v_x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0___boxed(lean_object* v_00_u03b2_334_, lean_object* v_a_335_, lean_object* v_x_336_){
_start:
{
uint8_t v_res_337_; lean_object* v_r_338_; 
v_res_337_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_CollectLooseBVars_main_spec__0_spec__0(v_00_u03b2_334_, v_a_335_, v_x_336_);
lean_dec(v_x_336_);
lean_dec_ref(v_a_335_);
v_r_338_ = lean_box(v_res_337_);
return v_r_338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2(lean_object* v_00_u03b2_339_, lean_object* v_data_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2___redArg(v_data_340_);
return v___x_341_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4(lean_object* v_00_u03b2_342_, lean_object* v_a_343_, lean_object* v_x_344_){
_start:
{
uint8_t v___x_345_; 
v___x_345_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___redArg(v_a_343_, v_x_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4___boxed(lean_object* v_00_u03b2_346_, lean_object* v_a_347_, lean_object* v_x_348_){
_start:
{
uint8_t v_res_349_; lean_object* v_r_350_; 
v_res_349_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__4(v_00_u03b2_346_, v_a_347_, v_x_348_);
lean_dec(v_x_348_);
lean_dec(v_a_347_);
v_r_350_ = lean_box(v_res_349_);
return v_r_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5(lean_object* v_00_u03b2_351_, lean_object* v_data_352_){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5___redArg(v_data_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_354_, lean_object* v_i_355_, lean_object* v_source_356_, lean_object* v_target_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3___redArg(v_i_355_, v_source_356_, v_target_357_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7(lean_object* v_00_u03b2_359_, lean_object* v_i_360_, lean_object* v_source_361_, lean_object* v_target_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7___redArg(v_i_360_, v_source_361_, v_target_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_364_, lean_object* v_x_365_, lean_object* v_x_366_){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__1_spec__2_spec__3_spec__5___redArg(v_x_365_, v_x_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7_spec__9(lean_object* v_00_u03b2_368_, lean_object* v_x_369_, lean_object* v_x_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_CollectLooseBVars_main_spec__2_spec__5_spec__7_spec__9___redArg(v_x_369_, v_x_370_);
return v___x_371_;
}
}
static lean_object* _init_l_Lean_Expr_collectLooseBVars___closed__0(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_372_ = lean_box(0);
v___x_373_ = lean_unsigned_to_nat(16u);
v___x_374_ = lean_mk_array(v___x_373_, v___x_372_);
return v___x_374_;
}
}
static lean_object* _init_l_Lean_Expr_collectLooseBVars___closed__1(void){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_375_ = lean_obj_once(&l_Lean_Expr_collectLooseBVars___closed__0, &l_Lean_Expr_collectLooseBVars___closed__0_once, _init_l_Lean_Expr_collectLooseBVars___closed__0);
v___x_376_ = lean_unsigned_to_nat(0u);
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v___x_375_);
return v___x_377_;
}
}
static lean_object* _init_l_Lean_Expr_collectLooseBVars___closed__2(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_378_ = lean_box(0);
v___x_379_ = lean_unsigned_to_nat(16u);
v___x_380_ = lean_mk_array(v___x_379_, v___x_378_);
return v___x_380_;
}
}
static lean_object* _init_l_Lean_Expr_collectLooseBVars___closed__3(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_381_ = lean_obj_once(&l_Lean_Expr_collectLooseBVars___closed__2, &l_Lean_Expr_collectLooseBVars___closed__2_once, _init_l_Lean_Expr_collectLooseBVars___closed__2);
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
return v___x_383_;
}
}
static lean_object* _init_l_Lean_Expr_collectLooseBVars___closed__4(void){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_obj_once(&l_Lean_Expr_collectLooseBVars___closed__3, &l_Lean_Expr_collectLooseBVars___closed__3_once, _init_l_Lean_Expr_collectLooseBVars___closed__3);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_collectLooseBVars(lean_object* v_e_386_, lean_object* v_offset_387_){
_start:
{
uint8_t v___x_388_; 
v___x_388_ = l_Lean_Expr_hasLooseBVars(v_e_386_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; 
lean_dec(v_offset_387_);
lean_dec_ref(v_e_386_);
v___x_389_ = lean_obj_once(&l_Lean_Expr_collectLooseBVars___closed__1, &l_Lean_Expr_collectLooseBVars___closed__1_once, _init_l_Lean_Expr_collectLooseBVars___closed__1);
return v___x_389_;
}
else
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v_snd_392_; lean_object* v_bvars_393_; 
v___x_390_ = lean_obj_once(&l_Lean_Expr_collectLooseBVars___closed__4, &l_Lean_Expr_collectLooseBVars___closed__4_once, _init_l_Lean_Expr_collectLooseBVars___closed__4);
v___x_391_ = l_Lean_Expr_CollectLooseBVars_main(v_e_386_, v_offset_387_, v___x_390_);
v_snd_392_ = lean_ctor_get(v___x_391_, 1);
lean_inc(v_snd_392_);
lean_dec_ref(v___x_391_);
v_bvars_393_ = lean_ctor_get(v_snd_392_, 1);
lean_inc_ref(v_bvars_393_);
lean_dec(v_snd_392_);
return v_bvars_393_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg(lean_object* v_upperBound_394_, lean_object* v_numVars_395_, lean_object* v_e_396_, lean_object* v_a_397_, lean_object* v_b_398_){
_start:
{
lean_object* v_a_400_; uint8_t v___x_404_; 
v___x_404_ = lean_nat_dec_lt(v_a_397_, v_upperBound_394_);
if (v___x_404_ == 0)
{
lean_dec(v_a_397_);
return v_b_398_;
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v___x_405_ = lean_unsigned_to_nat(1u);
v___x_406_ = lean_nat_sub(v_numVars_395_, v___x_405_);
v___x_407_ = lean_nat_sub(v___x_406_, v_a_397_);
lean_dec(v___x_406_);
v___x_408_ = lean_expr_has_loose_bvar(v_e_396_, v___x_407_);
lean_dec(v___x_407_);
if (v___x_408_ == 0)
{
v_a_400_ = v_b_398_;
goto v___jp_399_;
}
else
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_nat_shiftl(v___x_405_, v_a_397_);
v___x_410_ = lean_nat_lor(v_b_398_, v___x_409_);
lean_dec(v___x_409_);
lean_dec(v_b_398_);
v_a_400_ = v___x_410_;
goto v___jp_399_;
}
}
v___jp_399_:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_unsigned_to_nat(1u);
v___x_402_ = lean_nat_add(v_a_397_, v___x_401_);
lean_dec(v_a_397_);
v_a_397_ = v___x_402_;
v_b_398_ = v_a_400_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg___boxed(lean_object* v_upperBound_411_, lean_object* v_numVars_412_, lean_object* v_e_413_, lean_object* v_a_414_, lean_object* v_b_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg(v_upperBound_411_, v_numVars_412_, v_e_413_, v_a_414_, v_b_415_);
lean_dec_ref(v_e_413_);
lean_dec(v_numVars_412_);
lean_dec(v_upperBound_411_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarMask(lean_object* v_e_417_, lean_object* v_numVars_418_){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_unsigned_to_nat(0u);
v___x_420_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg(v_numVars_418_, v_numVars_418_, v_e_417_, v___x_419_, v___x_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_looseBVarMask___boxed(lean_object* v_e_421_, lean_object* v_numVars_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l_Lean_Expr_looseBVarMask(v_e_421_, v_numVars_422_);
lean_dec(v_numVars_422_);
lean_dec_ref(v_e_421_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0(lean_object* v_upperBound_424_, lean_object* v_numVars_425_, lean_object* v_e_426_, lean_object* v_inst_427_, lean_object* v_R_428_, lean_object* v_a_429_, lean_object* v_b_430_, lean_object* v_c_431_){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___redArg(v_upperBound_424_, v_numVars_425_, v_e_426_, v_a_429_, v_b_430_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0___boxed(lean_object* v_upperBound_433_, lean_object* v_numVars_434_, lean_object* v_e_435_, lean_object* v_inst_436_, lean_object* v_R_437_, lean_object* v_a_438_, lean_object* v_b_439_, lean_object* v_c_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Expr_looseBVarMask_spec__0(v_upperBound_433_, v_numVars_434_, v_e_435_, v_inst_436_, v_R_437_, v_a_438_, v_b_439_, v_c_440_);
lean_dec_ref(v_e_435_);
lean_dec(v_numVars_434_);
lean_dec(v_upperBound_433_);
return v_res_441_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_CollectLooseBVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_CollectLooseBVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_CollectLooseBVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_CollectLooseBVars(builtin);
}
#ifdef __cplusplus
}
#endif
