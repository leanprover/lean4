// Lean compiler output
// Module: Lean.Util.HasConstCache
// Imports: public import Lean.Expr public import Std.Data.HashMap.Raw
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_HasConstCache_containsUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_HasConstCache_containsUnsafe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; size_t v___x_6_; size_t v___x_7_; uint8_t v___x_8_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v___x_6_ = lean_ptr_addr(v_key_4_);
v___x_7_ = lean_ptr_addr(v_a_1_);
v___x_8_ = lean_usize_dec_eq(v___x_6_, v___x_7_);
if (v___x_8_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_8_;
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg___boxed(lean_object* v_a_10_, lean_object* v_x_11_){
_start:
{
uint8_t v_res_12_; lean_object* v_r_13_; 
v_res_12_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg(v_a_10_, v_x_11_);
lean_dec(v_x_11_);
lean_dec_ref(v_a_10_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2___redArg(lean_object* v_a_14_, lean_object* v_b_15_, lean_object* v_x_16_){
_start:
{
if (!lean_is_scalar(v_x_16_))
{
lean_object* v_key_17_; lean_object* v_value_18_; lean_object* v_tail_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_33_; 
v_key_17_ = lean_ctor_get(v_x_16_, 0);
v_value_18_ = lean_ctor_get(v_x_16_, 1);
v_tail_19_ = lean_ctor_get(v_x_16_, 2);
v_isSharedCheck_33_ = !lean_is_exclusive(v_x_16_);
if (v_isSharedCheck_33_ == 0)
{
v___x_21_ = v_x_16_;
v_isShared_22_ = v_isSharedCheck_33_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_tail_19_);
lean_inc(v_value_18_);
lean_inc(v_key_17_);
lean_dec(v_x_16_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_33_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
size_t v___x_23_; size_t v___x_24_; uint8_t v___x_25_; 
v___x_23_ = lean_ptr_addr(v_key_17_);
v___x_24_ = lean_ptr_addr(v_a_14_);
v___x_25_ = lean_usize_dec_eq(v___x_23_, v___x_24_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; lean_object* v___x_28_; 
v___x_26_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2___redArg(v_a_14_, v_b_15_, v_tail_19_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 2, v___x_26_);
v___x_28_ = v___x_21_;
goto v_reusejp_27_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v_key_17_);
lean_ctor_set(v_reuseFailAlloc_29_, 1, v_value_18_);
lean_ctor_set(v_reuseFailAlloc_29_, 2, v___x_26_);
v___x_28_ = v_reuseFailAlloc_29_;
goto v_reusejp_27_;
}
v_reusejp_27_:
{
return v___x_28_;
}
}
else
{
lean_object* v___x_31_; 
lean_dec(v_value_18_);
lean_dec(v_key_17_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 1, v_b_15_);
lean_ctor_set(v___x_21_, 0, v_a_14_);
v___x_31_ = v___x_21_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v_a_14_);
lean_ctor_set(v_reuseFailAlloc_32_, 1, v_b_15_);
lean_ctor_set(v_reuseFailAlloc_32_, 2, v_tail_19_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
}
else
{
lean_dec(v_b_15_);
lean_dec_ref(v_a_14_);
return v_x_16_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_34_, lean_object* v_x_35_){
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
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2___redArg(lean_object* v_i_62_, lean_object* v_source_63_, lean_object* v_target_64_){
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
v_target_71_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2_spec__3___redArg(v_target_64_, v_es_68_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1___redArg(lean_object* v_data_75_){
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
v___x_83_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2___redArg(v___x_79_, v_data_75_, v___x_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0___redArg(lean_object* v_m_84_, lean_object* v_a_85_, lean_object* v_b_86_){
_start:
{
lean_object* v_size_87_; lean_object* v_buckets_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_131_; 
v_size_87_ = lean_ctor_get(v_m_84_, 0);
v_buckets_88_ = lean_ctor_get(v_m_84_, 1);
v_isSharedCheck_131_ = !lean_is_exclusive(v_m_84_);
if (v_isSharedCheck_131_ == 0)
{
v___x_90_ = v_m_84_;
v_isShared_91_ = v_isSharedCheck_131_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_buckets_88_);
lean_inc(v_size_87_);
lean_dec(v_m_84_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_131_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v_fold_96_; uint64_t v___x_97_; uint64_t v___x_98_; uint64_t v___x_99_; size_t v___x_100_; size_t v___x_101_; size_t v___x_102_; size_t v___x_103_; size_t v___x_104_; lean_object* v_bkt_105_; uint8_t v___x_106_; 
v___x_92_ = lean_array_get_size(v_buckets_88_);
v___x_93_ = l_Lean_Expr_hash(v_a_85_);
v___x_94_ = 32ULL;
v___x_95_ = lean_uint64_shift_right(v___x_93_, v___x_94_);
v_fold_96_ = lean_uint64_xor(v___x_93_, v___x_95_);
v___x_97_ = 16ULL;
v___x_98_ = lean_uint64_shift_right(v_fold_96_, v___x_97_);
v___x_99_ = lean_uint64_xor(v_fold_96_, v___x_98_);
v___x_100_ = lean_uint64_to_usize(v___x_99_);
v___x_101_ = lean_usize_of_nat(v___x_92_);
v___x_102_ = ((size_t)1ULL);
v___x_103_ = lean_usize_sub(v___x_101_, v___x_102_);
v___x_104_ = lean_usize_land(v___x_100_, v___x_103_);
v_bkt_105_ = lean_array_uget_borrowed(v_buckets_88_, v___x_104_);
v___x_106_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg(v_a_85_, v_bkt_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; lean_object* v_size_x27_108_; lean_object* v___x_109_; lean_object* v_buckets_x27_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_107_ = lean_unsigned_to_nat(1u);
v_size_x27_108_ = lean_nat_add(v_size_87_, v___x_107_);
lean_dec(v_size_87_);
lean_inc(v_bkt_105_);
v___x_109_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_109_, 0, v_a_85_);
lean_ctor_set(v___x_109_, 1, v_b_86_);
lean_ctor_set(v___x_109_, 2, v_bkt_105_);
v_buckets_x27_110_ = lean_array_uset(v_buckets_88_, v___x_104_, v___x_109_);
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
v_val_117_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1___redArg(v_buckets_x27_110_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v_val_117_);
lean_ctor_set(v___x_90_, 0, v_size_x27_108_);
v___x_119_ = v___x_90_;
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
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v_buckets_x27_110_);
lean_ctor_set(v___x_90_, 0, v_size_x27_108_);
v___x_122_ = v___x_90_;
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
else
{
lean_object* v___x_124_; lean_object* v_buckets_x27_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_129_; 
lean_inc(v_bkt_105_);
v___x_124_ = lean_box(0);
v_buckets_x27_125_ = lean_array_uset(v_buckets_88_, v___x_104_, v___x_124_);
v___x_126_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2___redArg(v_a_85_, v_b_86_, v_bkt_105_);
v___x_127_ = lean_array_uset(v_buckets_x27_125_, v___x_104_, v___x_126_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v___x_127_);
v___x_129_ = v___x_90_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_size_87_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v___x_127_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
return v___x_129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(lean_object* v_e_132_, uint8_t v_r_133_, lean_object* v_a_134_){
_start:
{
lean_object* v_buckets_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v_buckets_135_ = lean_ctor_get(v_a_134_, 1);
v___x_136_ = lean_unsigned_to_nat(0u);
v___x_137_ = lean_array_get_size(v_buckets_135_);
v___x_138_ = lean_nat_dec_lt(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; 
lean_dec_ref(v_e_132_);
v___x_139_ = lean_box(v_r_133_);
v___x_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v_a_134_);
return v___x_140_;
}
else
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_141_ = lean_box(v_r_133_);
v___x_142_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0___redArg(v_a_134_, v_e_132_, v___x_141_);
v___x_143_ = lean_box(v_r_133_);
v___x_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v___x_142_);
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg___boxed(lean_object* v_e_145_, lean_object* v_r_146_, lean_object* v_a_147_){
_start:
{
uint8_t v_r_boxed_148_; lean_object* v_res_149_; 
v_r_boxed_148_ = lean_unbox(v_r_146_);
v_res_149_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_145_, v_r_boxed_148_, v_a_147_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache(lean_object* v_declNames_150_, lean_object* v_e_151_, uint8_t v_r_152_, lean_object* v_a_153_){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_151_, v_r_152_, v_a_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___boxed(lean_object* v_declNames_155_, lean_object* v_e_156_, lean_object* v_r_157_, lean_object* v_a_158_){
_start:
{
uint8_t v_r_boxed_159_; lean_object* v_res_160_; 
v_r_boxed_159_ = lean_unbox(v_r_157_);
v_res_160_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache(v_declNames_155_, v_e_156_, v_r_boxed_159_, v_a_158_);
lean_dec_ref(v_declNames_155_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0(lean_object* v_00_u03b2_161_, lean_object* v_m_162_, lean_object* v_a_163_, lean_object* v_b_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0___redArg(v_m_162_, v_a_163_, v_b_164_);
return v___x_165_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0(lean_object* v_00_u03b2_166_, lean_object* v_a_167_, lean_object* v_x_168_){
_start:
{
uint8_t v___x_169_; 
v___x_169_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___redArg(v_a_167_, v_x_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0___boxed(lean_object* v_00_u03b2_170_, lean_object* v_a_171_, lean_object* v_x_172_){
_start:
{
uint8_t v_res_173_; lean_object* v_r_174_; 
v_res_173_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__0(v_00_u03b2_170_, v_a_171_, v_x_172_);
lean_dec(v_x_172_);
lean_dec_ref(v_a_171_);
v_r_174_ = lean_box(v_res_173_);
return v_r_174_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1(lean_object* v_00_u03b2_175_, lean_object* v_data_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1___redArg(v_data_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2(lean_object* v_00_u03b2_178_, lean_object* v_a_179_, lean_object* v_b_180_, lean_object* v_x_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__2___redArg(v_a_179_, v_b_180_, v_x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_183_, lean_object* v_i_184_, lean_object* v_source_185_, lean_object* v_target_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2___redArg(v_i_184_, v_source_185_, v_target_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_188_, lean_object* v_x_189_, lean_object* v_x_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache_spec__0_spec__1_spec__2_spec__3___redArg(v_x_189_, v_x_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg(lean_object* v_a_192_, lean_object* v_x_193_){
_start:
{
if (!lean_is_scalar(v_x_193_))
{
lean_object* v_key_195_; lean_object* v_value_196_; lean_object* v_tail_197_; size_t v___x_198_; size_t v___x_199_; uint8_t v___x_200_; 
v_key_195_ = lean_ctor_get(v_x_193_, 0);
v_value_196_ = lean_ctor_get(v_x_193_, 1);
v_tail_197_ = lean_ctor_get(v_x_193_, 2);
v___x_198_ = lean_ptr_addr(v_key_195_);
v___x_199_ = lean_ptr_addr(v_a_192_);
v___x_200_ = lean_usize_dec_eq(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
v_x_193_ = v_tail_197_;
goto _start;
}
else
{
lean_object* v___x_202_; 
lean_inc(v_value_196_);
v___x_202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_202_, 0, v_value_196_);
return v___x_202_;
}
}
else
{
lean_object* v___x_194_; 
v___x_194_ = lean_box(0);
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg___boxed(lean_object* v_a_203_, lean_object* v_x_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg(v_a_203_, v_x_204_);
lean_dec(v_x_204_);
lean_dec_ref(v_a_203_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg(lean_object* v_m_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_buckets_208_; lean_object* v___x_209_; uint64_t v___x_210_; uint64_t v___x_211_; uint64_t v___x_212_; uint64_t v_fold_213_; uint64_t v___x_214_; uint64_t v___x_215_; uint64_t v___x_216_; size_t v___x_217_; size_t v___x_218_; size_t v___x_219_; size_t v___x_220_; size_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v_buckets_208_ = lean_ctor_get(v_m_206_, 1);
v___x_209_ = lean_array_get_size(v_buckets_208_);
v___x_210_ = l_Lean_Expr_hash(v_a_207_);
v___x_211_ = 32ULL;
v___x_212_ = lean_uint64_shift_right(v___x_210_, v___x_211_);
v_fold_213_ = lean_uint64_xor(v___x_210_, v___x_212_);
v___x_214_ = 16ULL;
v___x_215_ = lean_uint64_shift_right(v_fold_213_, v___x_214_);
v___x_216_ = lean_uint64_xor(v_fold_213_, v___x_215_);
v___x_217_ = lean_uint64_to_usize(v___x_216_);
v___x_218_ = lean_usize_of_nat(v___x_209_);
v___x_219_ = ((size_t)1ULL);
v___x_220_ = lean_usize_sub(v___x_218_, v___x_219_);
v___x_221_ = lean_usize_land(v___x_217_, v___x_220_);
v___x_222_ = lean_array_uget_borrowed(v_buckets_208_, v___x_221_);
v___x_223_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg(v_a_207_, v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg___boxed(lean_object* v_m_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg(v_m_224_, v_a_225_);
lean_dec_ref(v_a_225_);
lean_dec_ref(v_m_224_);
return v_res_226_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0_spec__0(lean_object* v_a_227_, lean_object* v_as_228_, size_t v_i_229_, size_t v_stop_230_){
_start:
{
uint8_t v___x_231_; 
v___x_231_ = lean_usize_dec_eq(v_i_229_, v_stop_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; uint8_t v___x_233_; 
v___x_232_ = lean_array_uget_borrowed(v_as_228_, v_i_229_);
v___x_233_ = lean_name_eq(v_a_227_, v___x_232_);
if (v___x_233_ == 0)
{
size_t v___x_234_; size_t v___x_235_; 
v___x_234_ = ((size_t)1ULL);
v___x_235_ = lean_usize_add(v_i_229_, v___x_234_);
v_i_229_ = v___x_235_;
goto _start;
}
else
{
return v___x_233_;
}
}
else
{
uint8_t v___x_237_; 
v___x_237_ = 0;
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0_spec__0___boxed(lean_object* v_a_238_, lean_object* v_as_239_, lean_object* v_i_240_, lean_object* v_stop_241_){
_start:
{
size_t v_i_boxed_242_; size_t v_stop_boxed_243_; uint8_t v_res_244_; lean_object* v_r_245_; 
v_i_boxed_242_ = lean_unbox_usize(v_i_240_);
lean_dec(v_i_240_);
v_stop_boxed_243_ = lean_unbox_usize(v_stop_241_);
lean_dec(v_stop_241_);
v_res_244_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0_spec__0(v_a_238_, v_as_239_, v_i_boxed_242_, v_stop_boxed_243_);
lean_dec_ref(v_as_239_);
lean_dec(v_a_238_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0(lean_object* v_as_246_, lean_object* v_a_247_){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_248_ = lean_unsigned_to_nat(0u);
v___x_249_ = lean_array_get_size(v_as_246_);
v___x_250_ = lean_nat_dec_lt(v___x_248_, v___x_249_);
if (v___x_250_ == 0)
{
return v___x_250_;
}
else
{
size_t v___x_251_; size_t v___x_252_; uint8_t v___x_253_; 
v___x_251_ = ((size_t)0ULL);
v___x_252_ = lean_usize_of_nat(v___x_249_);
v___x_253_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0_spec__0(v_a_247_, v_as_246_, v___x_251_, v___x_252_);
return v___x_253_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0___boxed(lean_object* v_as_254_, lean_object* v_a_255_){
_start:
{
uint8_t v_res_256_; lean_object* v_r_257_; 
v_res_256_ = l_Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0(v_as_254_, v_a_255_);
lean_dec(v_a_255_);
lean_dec_ref(v_as_254_);
v_r_257_ = lean_box(v_res_256_);
return v_r_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_HasConstCache_containsUnsafe(lean_object* v_declNames_258_, lean_object* v_e_259_, lean_object* v_a_260_){
_start:
{
lean_object* v_d_262_; lean_object* v_b_263_; lean_object* v___y_264_; lean_object* v_buckets_337_; lean_object* v___x_338_; lean_object* v___x_339_; uint8_t v___x_340_; 
v_buckets_337_ = lean_ctor_get(v_a_260_, 1);
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_array_get_size(v_buckets_337_);
v___x_340_ = lean_nat_dec_lt(v___x_338_, v___x_339_);
if (v___x_340_ == 0)
{
goto v___jp_277_;
}
else
{
lean_object* v___x_341_; 
v___x_341_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg(v_a_260_, v_e_259_);
if (lean_obj_tag(v___x_341_) == 1)
{
lean_object* v_val_342_; lean_object* v___x_343_; 
lean_dec_ref(v_e_259_);
v_val_342_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_val_342_);
lean_dec_ref_known(v___x_341_, 1);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v_val_342_);
lean_ctor_set(v___x_343_, 1, v_a_260_);
return v___x_343_;
}
else
{
lean_dec(v___x_341_);
goto v___jp_277_;
}
}
v___jp_261_:
{
lean_object* v___x_265_; lean_object* v_fst_266_; uint8_t v___x_267_; 
v___x_265_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_d_262_, v___y_264_);
v_fst_266_ = lean_ctor_get(v___x_265_, 0);
v___x_267_ = lean_unbox(v_fst_266_);
if (v___x_267_ == 0)
{
lean_object* v_snd_268_; lean_object* v___x_269_; lean_object* v_fst_270_; lean_object* v_snd_271_; uint8_t v___x_272_; lean_object* v___x_273_; 
v_snd_268_ = lean_ctor_get(v___x_265_, 1);
lean_inc(v_snd_268_);
lean_dec_ref(v___x_265_);
v___x_269_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_b_263_, v_snd_268_);
v_fst_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_fst_270_);
v_snd_271_ = lean_ctor_get(v___x_269_, 1);
lean_inc(v_snd_271_);
lean_dec_ref(v___x_269_);
v___x_272_ = lean_unbox(v_fst_270_);
lean_dec(v_fst_270_);
v___x_273_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_272_, v_snd_271_);
return v___x_273_;
}
else
{
lean_object* v_snd_274_; uint8_t v___x_275_; lean_object* v___x_276_; 
lean_inc(v_fst_266_);
lean_dec_ref(v_b_263_);
v_snd_274_ = lean_ctor_get(v___x_265_, 1);
lean_inc(v_snd_274_);
lean_dec_ref(v___x_265_);
v___x_275_ = lean_unbox(v_fst_266_);
lean_dec(v_fst_266_);
v___x_276_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_275_, v_snd_274_);
return v___x_276_;
}
}
v___jp_277_:
{
switch(lean_ptr_tag(v_e_259_))
{
case 4:
{
lean_object* v_declName_278_; uint8_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v_declName_278_ = lean_ctor_get(v_e_259_, 0);
lean_inc(v_declName_278_);
lean_dec_ref_known(v_e_259_, 2);
v___x_279_ = l_Array_contains___at___00Lean_HasConstCache_containsUnsafe_spec__0(v_declNames_258_, v_declName_278_);
lean_dec(v_declName_278_);
v___x_280_ = lean_box(v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v_a_260_);
return v___x_281_;
}
case 5:
{
lean_object* v_fn_282_; lean_object* v_arg_283_; lean_object* v___x_284_; lean_object* v_fst_285_; uint8_t v___x_286_; 
v_fn_282_ = lean_ctor_get(v_e_259_, 0);
v_arg_283_ = lean_ctor_get(v_e_259_, 1);
lean_inc_ref(v_fn_282_);
v___x_284_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_fn_282_, v_a_260_);
v_fst_285_ = lean_ctor_get(v___x_284_, 0);
v___x_286_ = lean_unbox(v_fst_285_);
if (v___x_286_ == 0)
{
lean_object* v_snd_287_; lean_object* v___x_288_; lean_object* v_fst_289_; lean_object* v_snd_290_; uint8_t v___x_291_; lean_object* v___x_292_; 
v_snd_287_ = lean_ctor_get(v___x_284_, 1);
lean_inc(v_snd_287_);
lean_dec_ref(v___x_284_);
lean_inc_ref(v_arg_283_);
v___x_288_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_arg_283_, v_snd_287_);
v_fst_289_ = lean_ctor_get(v___x_288_, 0);
lean_inc(v_fst_289_);
v_snd_290_ = lean_ctor_get(v___x_288_, 1);
lean_inc(v_snd_290_);
lean_dec_ref(v___x_288_);
v___x_291_ = lean_unbox(v_fst_289_);
lean_dec(v_fst_289_);
v___x_292_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_291_, v_snd_290_);
return v___x_292_;
}
else
{
lean_object* v_snd_293_; uint8_t v___x_294_; lean_object* v___x_295_; 
lean_inc(v_fst_285_);
v_snd_293_ = lean_ctor_get(v___x_284_, 1);
lean_inc(v_snd_293_);
lean_dec_ref(v___x_284_);
v___x_294_ = lean_unbox(v_fst_285_);
lean_dec(v_fst_285_);
v___x_295_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_294_, v_snd_293_);
return v___x_295_;
}
}
case 6:
{
lean_object* v_binderType_296_; lean_object* v_body_297_; 
v_binderType_296_ = lean_ctor_get(v_e_259_, 1);
v_body_297_ = lean_ctor_get(v_e_259_, 2);
lean_inc_ref(v_body_297_);
lean_inc_ref(v_binderType_296_);
v_d_262_ = v_binderType_296_;
v_b_263_ = v_body_297_;
v___y_264_ = v_a_260_;
goto v___jp_261_;
}
case 7:
{
lean_object* v_binderType_298_; lean_object* v_body_299_; 
v_binderType_298_ = lean_ctor_get(v_e_259_, 1);
v_body_299_ = lean_ctor_get(v_e_259_, 2);
lean_inc_ref(v_body_299_);
lean_inc_ref(v_binderType_298_);
v_d_262_ = v_binderType_298_;
v_b_263_ = v_body_299_;
v___y_264_ = v_a_260_;
goto v___jp_261_;
}
case 8:
{
lean_object* v_type_300_; lean_object* v_value_301_; lean_object* v_body_302_; lean_object* v___x_303_; lean_object* v_fst_304_; uint8_t v___x_305_; 
v_type_300_ = lean_ctor_get(v_e_259_, 1);
v_value_301_ = lean_ctor_get(v_e_259_, 2);
v_body_302_ = lean_ctor_get(v_e_259_, 3);
lean_inc_ref(v_type_300_);
v___x_303_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_type_300_, v_a_260_);
v_fst_304_ = lean_ctor_get(v___x_303_, 0);
v___x_305_ = lean_unbox(v_fst_304_);
if (v___x_305_ == 0)
{
lean_object* v_snd_306_; lean_object* v___x_307_; lean_object* v_fst_308_; uint8_t v___x_309_; 
v_snd_306_ = lean_ctor_get(v___x_303_, 1);
lean_inc(v_snd_306_);
lean_dec_ref(v___x_303_);
lean_inc_ref(v_value_301_);
v___x_307_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_value_301_, v_snd_306_);
v_fst_308_ = lean_ctor_get(v___x_307_, 0);
v___x_309_ = lean_unbox(v_fst_308_);
if (v___x_309_ == 0)
{
lean_object* v_snd_310_; lean_object* v___x_311_; lean_object* v_fst_312_; lean_object* v_snd_313_; uint8_t v___x_314_; lean_object* v___x_315_; 
v_snd_310_ = lean_ctor_get(v___x_307_, 1);
lean_inc(v_snd_310_);
lean_dec_ref(v___x_307_);
lean_inc_ref(v_body_302_);
v___x_311_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_body_302_, v_snd_310_);
v_fst_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_fst_312_);
v_snd_313_ = lean_ctor_get(v___x_311_, 1);
lean_inc(v_snd_313_);
lean_dec_ref(v___x_311_);
v___x_314_ = lean_unbox(v_fst_312_);
lean_dec(v_fst_312_);
v___x_315_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_314_, v_snd_313_);
return v___x_315_;
}
else
{
lean_object* v_snd_316_; uint8_t v___x_317_; lean_object* v___x_318_; 
lean_inc(v_fst_308_);
v_snd_316_ = lean_ctor_get(v___x_307_, 1);
lean_inc(v_snd_316_);
lean_dec_ref(v___x_307_);
v___x_317_ = lean_unbox(v_fst_308_);
lean_dec(v_fst_308_);
v___x_318_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_317_, v_snd_316_);
return v___x_318_;
}
}
else
{
lean_object* v_snd_319_; uint8_t v___x_320_; lean_object* v___x_321_; 
lean_inc(v_fst_304_);
v_snd_319_ = lean_ctor_get(v___x_303_, 1);
lean_inc(v_snd_319_);
lean_dec_ref(v___x_303_);
v___x_320_ = lean_unbox(v_fst_304_);
lean_dec(v_fst_304_);
v___x_321_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_320_, v_snd_319_);
return v___x_321_;
}
}
case 10:
{
lean_object* v_expr_322_; lean_object* v___x_323_; lean_object* v_fst_324_; lean_object* v_snd_325_; uint8_t v___x_326_; lean_object* v___x_327_; 
v_expr_322_ = lean_ctor_get(v_e_259_, 1);
lean_inc_ref(v_expr_322_);
v___x_323_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_expr_322_, v_a_260_);
v_fst_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_fst_324_);
v_snd_325_ = lean_ctor_get(v___x_323_, 1);
lean_inc(v_snd_325_);
lean_dec_ref(v___x_323_);
v___x_326_ = lean_unbox(v_fst_324_);
lean_dec(v_fst_324_);
v___x_327_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_326_, v_snd_325_);
return v___x_327_;
}
case 11:
{
lean_object* v_struct_328_; lean_object* v___x_329_; lean_object* v_fst_330_; lean_object* v_snd_331_; uint8_t v___x_332_; lean_object* v___x_333_; 
v_struct_328_ = lean_ctor_get(v_e_259_, 2);
lean_inc_ref(v_struct_328_);
v___x_329_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_258_, v_struct_328_, v_a_260_);
v_fst_330_ = lean_ctor_get(v___x_329_, 0);
lean_inc(v_fst_330_);
v_snd_331_ = lean_ctor_get(v___x_329_, 1);
lean_inc(v_snd_331_);
lean_dec_ref(v___x_329_);
v___x_332_ = lean_unbox(v_fst_330_);
lean_dec(v_fst_330_);
v___x_333_ = l___private_Lean_Util_HasConstCache_0__Lean_HasConstCache_containsUnsafe_cache___redArg(v_e_259_, v___x_332_, v_snd_331_);
return v___x_333_;
}
default: 
{
uint8_t v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
lean_dec_ref(v_e_259_);
v___x_334_ = 0;
v___x_335_ = lean_box(v___x_334_);
v___x_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
lean_ctor_set(v___x_336_, 1, v_a_260_);
return v___x_336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_HasConstCache_containsUnsafe___boxed(lean_object* v_declNames_344_, lean_object* v_e_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_HasConstCache_containsUnsafe(v_declNames_344_, v_e_345_, v_a_346_);
lean_dec_ref(v_declNames_344_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1(lean_object* v_00_u03b2_348_, lean_object* v_m_349_, lean_object* v_a_350_){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___redArg(v_m_349_, v_a_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1___boxed(lean_object* v_00_u03b2_352_, lean_object* v_m_353_, lean_object* v_a_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1(v_00_u03b2_352_, v_m_353_, v_a_354_);
lean_dec_ref(v_a_354_);
lean_dec_ref(v_m_353_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2(lean_object* v_00_u03b2_356_, lean_object* v_a_357_, lean_object* v_x_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___redArg(v_a_357_, v_x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2___boxed(lean_object* v_00_u03b2_360_, lean_object* v_a_361_, lean_object* v_x_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_HasConstCache_containsUnsafe_spec__1_spec__2(v_00_u03b2_360_, v_a_361_, v_x_362_);
lean_dec(v_x_362_);
lean_dec_ref(v_a_361_);
return v_res_363_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Raw(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_HasConstCache(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_HasConstCache(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Raw(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_HasConstCache(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_HasConstCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_HasConstCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_HasConstCache(builtin);
}
#ifdef __cplusplus
}
#endif
