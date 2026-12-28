// Lean compiler output
// Module: Lean.Util.SortExprs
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_expr_lt(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_sortExprs___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_sortExprs___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_sortExprs___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_sortExprs___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_sortExprs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_sortExprs___closed__0;
static lean_once_cell_t l_Lean_sortExprs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_sortExprs___closed__1;
static lean_once_cell_t l_Lean_sortExprs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_sortExprs___closed__2;
static const lean_closure_object l_Lean_sortExprs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_sortExprs___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_sortExprs___closed__3 = (const lean_object*)&l_Lean_sortExprs___closed__3_value;
static const lean_closure_object l_Lean_sortExprs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_sortExprs___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_sortExprs___closed__4 = (const lean_object*)&l_Lean_sortExprs___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_sortExprs(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_sortExprs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_sortExprs___lam__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_fst_3_; lean_object* v_fst_4_; uint8_t v___x_5_; 
v_fst_3_ = lean_ctor_get(v_x_1_, 0);
v_fst_4_ = lean_ctor_get(v_x_2_, 0);
v___x_5_ = lean_expr_lt(v_fst_4_, v_fst_3_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_sortExprs___lam__0___boxed(lean_object* v_x_6_, lean_object* v_x_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_Lean_sortExprs___lam__0(v_x_6_, v_x_7_);
lean_dec_ref(v_x_7_);
lean_dec_ref(v_x_6_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t l_Lean_sortExprs___lam__1(lean_object* v_x_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_fst_12_; lean_object* v_fst_13_; uint8_t v___x_14_; 
v_fst_12_ = lean_ctor_get(v_x_10_, 0);
v_fst_13_ = lean_ctor_get(v_x_11_, 0);
v___x_14_ = lean_expr_lt(v_fst_12_, v_fst_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_sortExprs___lam__1___boxed(lean_object* v_x_15_, lean_object* v_x_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = l_Lean_sortExprs___lam__1(v_x_15_, v_x_16_);
lean_dec_ref(v_x_16_);
lean_dec_ref(v_x_15_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(size_t v_sz_19_, size_t v_i_20_, lean_object* v_bs_21_){
_start:
{
uint8_t v___x_22_; 
v___x_22_ = lean_usize_dec_lt(v_i_20_, v_sz_19_);
if (v___x_22_ == 0)
{
return v_bs_21_;
}
else
{
lean_object* v_v_23_; lean_object* v_fst_24_; lean_object* v___x_25_; lean_object* v_bs_x27_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; 
v_v_23_ = lean_array_uget_borrowed(v_bs_21_, v_i_20_);
v_fst_24_ = lean_ctor_get(v_v_23_, 0);
lean_inc(v_fst_24_);
v___x_25_ = lean_unsigned_to_nat(0u);
v_bs_x27_26_ = lean_array_uset(v_bs_21_, v_i_20_, v___x_25_);
v___x_27_ = ((size_t)1ULL);
v___x_28_ = lean_usize_add(v_i_20_, v___x_27_);
v___x_29_ = lean_array_uset(v_bs_x27_26_, v_i_20_, v_fst_24_);
v_i_20_ = v___x_28_;
v_bs_21_ = v___x_29_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1___boxed(lean_object* v_sz_31_, lean_object* v_i_32_, lean_object* v_bs_33_){
_start:
{
size_t v_sz_boxed_34_; size_t v_i_boxed_35_; lean_object* v_res_36_; 
v_sz_boxed_34_ = lean_unbox_usize(v_sz_31_);
lean_dec(v_sz_31_);
v_i_boxed_35_ = lean_unbox_usize(v_i_32_);
lean_dec(v_i_32_);
v_res_36_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(v_sz_boxed_34_, v_i_boxed_35_, v_bs_33_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(lean_object* v_a_37_, lean_object* v_b_38_, lean_object* v_x_39_){
_start:
{
if (!lean_is_scalar(v_x_39_))
{
lean_object* v_key_40_; lean_object* v_value_41_; lean_object* v_tail_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_54_; 
v_key_40_ = lean_ctor_get(v_x_39_, 0);
v_value_41_ = lean_ctor_get(v_x_39_, 1);
v_tail_42_ = lean_ctor_get(v_x_39_, 2);
v_isSharedCheck_54_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_54_ == 0)
{
v___x_44_ = v_x_39_;
v_isShared_45_ = v_isSharedCheck_54_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_tail_42_);
lean_inc(v_value_41_);
lean_inc(v_key_40_);
lean_dec(v_x_39_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_54_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
uint8_t v___x_46_; 
v___x_46_ = lean_nat_dec_eq(v_key_40_, v_a_37_);
if (v___x_46_ == 0)
{
lean_object* v___x_47_; lean_object* v___x_49_; 
v___x_47_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(v_a_37_, v_b_38_, v_tail_42_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 2, v___x_47_);
v___x_49_ = v___x_44_;
goto v_reusejp_48_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v_key_40_);
lean_ctor_set(v_reuseFailAlloc_50_, 1, v_value_41_);
lean_ctor_set(v_reuseFailAlloc_50_, 2, v___x_47_);
v___x_49_ = v_reuseFailAlloc_50_;
goto v_reusejp_48_;
}
v_reusejp_48_:
{
return v___x_49_;
}
}
else
{
lean_object* v___x_52_; 
lean_dec(v_value_41_);
lean_dec(v_key_40_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 1, v_b_38_);
lean_ctor_set(v___x_44_, 0, v_a_37_);
v___x_52_ = v___x_44_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_a_37_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v_b_38_);
lean_ctor_set(v_reuseFailAlloc_53_, 2, v_tail_42_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
}
else
{
lean_dec(v_b_38_);
lean_dec(v_a_37_);
return v_x_39_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(lean_object* v_x_55_, lean_object* v_x_56_){
_start:
{
if (!lean_is_scalar(v_x_56_))
{
lean_object* v_key_57_; lean_object* v_value_58_; lean_object* v_tail_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_82_; 
v_key_57_ = lean_ctor_get(v_x_56_, 0);
v_value_58_ = lean_ctor_get(v_x_56_, 1);
v_tail_59_ = lean_ctor_get(v_x_56_, 2);
v_isSharedCheck_82_ = !lean_is_exclusive(v_x_56_);
if (v_isSharedCheck_82_ == 0)
{
v___x_61_ = v_x_56_;
v_isShared_62_ = v_isSharedCheck_82_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_tail_59_);
lean_inc(v_value_58_);
lean_inc(v_key_57_);
lean_dec(v_x_56_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_82_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_63_; uint64_t v___x_64_; uint64_t v___x_65_; uint64_t v___x_66_; uint64_t v_fold_67_; uint64_t v___x_68_; uint64_t v___x_69_; uint64_t v___x_70_; size_t v___x_71_; size_t v___x_72_; size_t v___x_73_; size_t v___x_74_; size_t v___x_75_; lean_object* v___x_76_; lean_object* v___x_78_; 
v___x_63_ = lean_array_get_size(v_x_55_);
v___x_64_ = lean_uint64_of_nat(v_key_57_);
v___x_65_ = 32ULL;
v___x_66_ = lean_uint64_shift_right(v___x_64_, v___x_65_);
v_fold_67_ = lean_uint64_xor(v___x_64_, v___x_66_);
v___x_68_ = 16ULL;
v___x_69_ = lean_uint64_shift_right(v_fold_67_, v___x_68_);
v___x_70_ = lean_uint64_xor(v_fold_67_, v___x_69_);
v___x_71_ = lean_uint64_to_usize(v___x_70_);
v___x_72_ = lean_usize_of_nat(v___x_63_);
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_sub(v___x_72_, v___x_73_);
v___x_75_ = lean_usize_land(v___x_71_, v___x_74_);
v___x_76_ = lean_array_uget_borrowed(v_x_55_, v___x_75_);
lean_inc(v___x_76_);
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 2, v___x_76_);
v___x_78_ = v___x_61_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v_key_57_);
lean_ctor_set(v_reuseFailAlloc_81_, 1, v_value_58_);
lean_ctor_set(v_reuseFailAlloc_81_, 2, v___x_76_);
v___x_78_ = v_reuseFailAlloc_81_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
lean_object* v___x_79_; 
v___x_79_ = lean_array_uset(v_x_55_, v___x_75_, v___x_78_);
v_x_55_ = v___x_79_;
v_x_56_ = v_tail_59_;
goto _start;
}
}
}
else
{
return v_x_55_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(lean_object* v_i_83_, lean_object* v_source_84_, lean_object* v_target_85_){
_start:
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = lean_array_get_size(v_source_84_);
v___x_87_ = lean_nat_dec_lt(v_i_83_, v___x_86_);
if (v___x_87_ == 0)
{
lean_dec_ref(v_source_84_);
lean_dec(v_i_83_);
return v_target_85_;
}
else
{
lean_object* v_xs_88_; lean_object* v_es_89_; lean_object* v___x_90_; lean_object* v_source_91_; lean_object* v_target_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v_xs_88_ = lean_ensure_exclusive_array(v_source_84_);
v_es_89_ = lean_array_fget_borrowed(v_xs_88_, v_i_83_);
v___x_90_ = lean_box(0);
v_source_91_ = lean_array_fset_exclusive_no_dec(v_xs_88_, v_i_83_, v___x_90_);
v_target_92_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(v_target_85_, v_es_89_);
v___x_93_ = lean_unsigned_to_nat(1u);
v___x_94_ = lean_nat_add(v_i_83_, v___x_93_);
lean_dec(v_i_83_);
v_i_83_ = v___x_94_;
v_source_84_ = v_source_91_;
v_target_85_ = v_target_92_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(lean_object* v_data_96_){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v_nbuckets_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_97_ = lean_array_get_size(v_data_96_);
v___x_98_ = lean_unsigned_to_nat(2u);
v_nbuckets_99_ = lean_nat_mul(v___x_97_, v___x_98_);
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_box(0);
v___x_102_ = lean_mk_array(v_nbuckets_99_, v___x_101_);
v___x_103_ = lean_array_propagate_mark(v_data_96_, v___x_102_);
v___x_104_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(v___x_100_, v_data_96_, v___x_103_);
return v___x_104_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(lean_object* v_a_105_, lean_object* v_x_106_){
_start:
{
if (!lean_is_scalar(v_x_106_))
{
lean_object* v_key_108_; lean_object* v_tail_109_; uint8_t v___x_110_; 
v_key_108_ = lean_ctor_get(v_x_106_, 0);
v_tail_109_ = lean_ctor_get(v_x_106_, 2);
v___x_110_ = lean_nat_dec_eq(v_key_108_, v_a_105_);
if (v___x_110_ == 0)
{
v_x_106_ = v_tail_109_;
goto _start;
}
else
{
return v___x_110_;
}
}
else
{
uint8_t v___x_107_; 
v___x_107_ = 0;
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg___boxed(lean_object* v_a_112_, lean_object* v_x_113_){
_start:
{
uint8_t v_res_114_; lean_object* v_r_115_; 
v_res_114_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(v_a_112_, v_x_113_);
lean_dec(v_x_113_);
lean_dec(v_a_112_);
v_r_115_ = lean_box(v_res_114_);
return v_r_115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(lean_object* v_m_116_, lean_object* v_a_117_, lean_object* v_b_118_){
_start:
{
lean_object* v_size_119_; lean_object* v_buckets_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_163_; 
v_size_119_ = lean_ctor_get(v_m_116_, 0);
v_buckets_120_ = lean_ctor_get(v_m_116_, 1);
v_isSharedCheck_163_ = !lean_is_exclusive(v_m_116_);
if (v_isSharedCheck_163_ == 0)
{
v___x_122_ = v_m_116_;
v_isShared_123_ = v_isSharedCheck_163_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_buckets_120_);
lean_inc(v_size_119_);
lean_dec(v_m_116_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_163_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; uint64_t v_fold_128_; uint64_t v___x_129_; uint64_t v___x_130_; uint64_t v___x_131_; size_t v___x_132_; size_t v___x_133_; size_t v___x_134_; size_t v___x_135_; size_t v___x_136_; lean_object* v_bkt_137_; uint8_t v___x_138_; 
v___x_124_ = lean_array_get_size(v_buckets_120_);
v___x_125_ = lean_uint64_of_nat(v_a_117_);
v___x_126_ = 32ULL;
v___x_127_ = lean_uint64_shift_right(v___x_125_, v___x_126_);
v_fold_128_ = lean_uint64_xor(v___x_125_, v___x_127_);
v___x_129_ = 16ULL;
v___x_130_ = lean_uint64_shift_right(v_fold_128_, v___x_129_);
v___x_131_ = lean_uint64_xor(v_fold_128_, v___x_130_);
v___x_132_ = lean_uint64_to_usize(v___x_131_);
v___x_133_ = lean_usize_of_nat(v___x_124_);
v___x_134_ = ((size_t)1ULL);
v___x_135_ = lean_usize_sub(v___x_133_, v___x_134_);
v___x_136_ = lean_usize_land(v___x_132_, v___x_135_);
v_bkt_137_ = lean_array_uget_borrowed(v_buckets_120_, v___x_136_);
v___x_138_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(v_a_117_, v_bkt_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v_size_x27_140_; lean_object* v___x_141_; lean_object* v_buckets_x27_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_139_ = lean_unsigned_to_nat(1u);
v_size_x27_140_ = lean_nat_add(v_size_119_, v___x_139_);
lean_dec(v_size_119_);
lean_inc(v_bkt_137_);
v___x_141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_141_, 0, v_a_117_);
lean_ctor_set(v___x_141_, 1, v_b_118_);
lean_ctor_set(v___x_141_, 2, v_bkt_137_);
v_buckets_x27_142_ = lean_array_uset(v_buckets_120_, v___x_136_, v___x_141_);
v___x_143_ = lean_unsigned_to_nat(4u);
v___x_144_ = lean_nat_mul(v_size_x27_140_, v___x_143_);
v___x_145_ = lean_unsigned_to_nat(3u);
v___x_146_ = lean_nat_div(v___x_144_, v___x_145_);
lean_dec(v___x_144_);
v___x_147_ = lean_array_get_size(v_buckets_x27_142_);
v___x_148_ = lean_nat_dec_le(v___x_146_, v___x_147_);
lean_dec(v___x_146_);
if (v___x_148_ == 0)
{
lean_object* v_val_149_; lean_object* v___x_151_; 
v_val_149_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(v_buckets_x27_142_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v_val_149_);
lean_ctor_set(v___x_122_, 0, v_size_x27_140_);
v___x_151_ = v___x_122_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_size_x27_140_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_val_149_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
return v___x_151_;
}
}
else
{
lean_object* v___x_154_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v_buckets_x27_142_);
lean_ctor_set(v___x_122_, 0, v_size_x27_140_);
v___x_154_ = v___x_122_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_size_x27_140_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_buckets_x27_142_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
else
{
lean_object* v___x_156_; lean_object* v_buckets_x27_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_161_; 
lean_inc(v_bkt_137_);
v___x_156_ = lean_box(0);
v_buckets_x27_157_ = lean_array_uset(v_buckets_120_, v___x_136_, v___x_156_);
v___x_158_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(v_a_117_, v_b_118_, v_bkt_137_);
v___x_159_ = lean_array_uset(v_buckets_x27_157_, v___x_136_, v___x_158_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_159_);
v___x_161_ = v___x_122_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_size_119_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v___x_159_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(lean_object* v_as_164_, size_t v_i_165_, size_t v_stop_166_, lean_object* v_b_167_){
_start:
{
uint8_t v___x_168_; 
v___x_168_ = lean_usize_dec_eq(v_i_165_, v_stop_166_);
if (v___x_168_ == 0)
{
lean_object* v_fst_169_; lean_object* v_snd_170_; lean_object* v___x_171_; lean_object* v_snd_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_185_; 
v_fst_169_ = lean_ctor_get(v_b_167_, 0);
lean_inc(v_fst_169_);
v_snd_170_ = lean_ctor_get(v_b_167_, 1);
lean_inc(v_snd_170_);
lean_dec_ref(v_b_167_);
v___x_171_ = lean_array_uget(v_as_164_, v_i_165_);
v_snd_172_ = lean_ctor_get(v___x_171_, 1);
v_isSharedCheck_185_ = !lean_is_exclusive(v___x_171_);
if (v_isSharedCheck_185_ == 0)
{
lean_object* v_unused_186_; 
v_unused_186_ = lean_ctor_get(v___x_171_, 0);
lean_dec(v_unused_186_);
v___x_174_ = v___x_171_;
v_isShared_175_ = v_isSharedCheck_185_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_snd_172_);
lean_dec(v___x_171_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_185_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_180_; 
v___x_176_ = lean_unsigned_to_nat(1u);
v___x_177_ = lean_nat_add(v_fst_169_, v___x_176_);
v___x_178_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(v_snd_170_, v_snd_172_, v_fst_169_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 1, v___x_178_);
lean_ctor_set(v___x_174_, 0, v___x_177_);
v___x_180_ = v___x_174_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_177_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v___x_178_);
v___x_180_ = v_reuseFailAlloc_184_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
size_t v___x_181_; size_t v___x_182_; 
v___x_181_ = ((size_t)1ULL);
v___x_182_ = lean_usize_add(v_i_165_, v___x_181_);
v_i_165_ = v___x_182_;
v_b_167_ = v___x_180_;
goto _start;
}
}
}
else
{
return v_b_167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2___boxed(lean_object* v_as_187_, lean_object* v_i_188_, lean_object* v_stop_189_, lean_object* v_b_190_){
_start:
{
size_t v_i_boxed_191_; size_t v_stop_boxed_192_; lean_object* v_res_193_; 
v_i_boxed_191_ = lean_unbox_usize(v_i_188_);
lean_dec(v_i_188_);
v_stop_boxed_192_ = lean_unbox_usize(v_stop_189_);
lean_dec(v_stop_189_);
v_res_193_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(v_as_187_, v_i_boxed_191_, v_stop_boxed_192_, v_b_190_);
lean_dec_ref(v_as_187_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg(lean_object* v_as_194_, size_t v_lo_195_, size_t v_hi_196_, size_t v_i_197_, size_t v_k_198_){
_start:
{
uint8_t v___x_199_; 
v___x_199_ = lean_usize_dec_lt(v_k_198_, v_hi_196_);
if (v___x_199_ == 0)
{
uint8_t v___x_200_; 
v___x_200_ = lean_usize_dec_eq(v_lo_195_, v_hi_196_);
if (v___x_200_ == 0)
{
lean_object* v_as_201_; uint8_t v___x_202_; 
v_as_201_ = lean_array_uswap(v_as_194_, v_i_197_, v_hi_196_);
v___x_202_ = lean_usize_dec_le(v_hi_196_, v_i_197_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; size_t v___x_204_; size_t v___x_205_; 
v___x_203_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg(v_as_201_, v_lo_195_, v_i_197_, v_lo_195_, v_lo_195_);
v___x_204_ = ((size_t)1ULL);
v___x_205_ = lean_usize_add(v_i_197_, v___x_204_);
v_as_194_ = v___x_203_;
v_lo_195_ = v___x_205_;
v_i_197_ = v___x_205_;
v_k_198_ = v___x_205_;
goto _start;
}
else
{
return v_as_201_;
}
}
else
{
return v_as_194_;
}
}
else
{
lean_object* v___y_208_; uint8_t v___x_220_; 
v___x_220_ = lean_usize_dec_eq(v_k_198_, v_lo_195_);
if (v___x_220_ == 0)
{
v___y_208_ = v_as_194_;
goto v___jp_207_;
}
else
{
size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; size_t v_mid_224_; lean_object* v___y_226_; lean_object* v___y_232_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_221_ = lean_usize_sub(v_hi_196_, v_lo_195_);
v___x_222_ = ((size_t)1ULL);
v___x_223_ = lean_usize_shift_right(v___x_221_, v___x_222_);
v_mid_224_ = lean_usize_add(v_lo_195_, v___x_223_);
v___x_237_ = lean_array_uget_borrowed(v_as_194_, v_mid_224_);
v___x_238_ = lean_array_uget_borrowed(v_as_194_, v_lo_195_);
v___x_239_ = l_Lean_sortExprs___lam__0(v___x_237_, v___x_238_);
if (v___x_239_ == 0)
{
v___y_232_ = v_as_194_;
goto v___jp_231_;
}
else
{
lean_object* v___x_240_; 
v___x_240_ = lean_array_uswap(v_as_194_, v_lo_195_, v_mid_224_);
v___y_232_ = v___x_240_;
goto v___jp_231_;
}
v___jp_225_:
{
lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_227_ = lean_array_uget_borrowed(v___y_226_, v_mid_224_);
v___x_228_ = lean_array_uget_borrowed(v___y_226_, v_hi_196_);
v___x_229_ = l_Lean_sortExprs___lam__0(v___x_227_, v___x_228_);
if (v___x_229_ == 0)
{
v___y_208_ = v___y_226_;
goto v___jp_207_;
}
else
{
lean_object* v___x_230_; 
v___x_230_ = lean_array_uswap(v___y_226_, v_mid_224_, v_hi_196_);
v___y_208_ = v___x_230_;
goto v___jp_207_;
}
}
v___jp_231_:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_233_ = lean_array_uget_borrowed(v___y_232_, v_hi_196_);
v___x_234_ = lean_array_uget_borrowed(v___y_232_, v_lo_195_);
v___x_235_ = l_Lean_sortExprs___lam__0(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
v___y_226_ = v___y_232_;
goto v___jp_225_;
}
else
{
lean_object* v___x_236_; 
v___x_236_ = lean_array_uswap(v___y_232_, v_lo_195_, v_hi_196_);
v___y_226_ = v___x_236_;
goto v___jp_225_;
}
}
}
v___jp_207_:
{
lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_209_ = lean_array_uget_borrowed(v___y_208_, v_k_198_);
v___x_210_ = lean_array_uget_borrowed(v___y_208_, v_hi_196_);
v___x_211_ = l_Lean_sortExprs___lam__0(v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
size_t v___x_212_; size_t v___x_213_; 
v___x_212_ = ((size_t)1ULL);
v___x_213_ = lean_usize_add(v_k_198_, v___x_212_);
v_as_194_ = v___y_208_;
v_k_198_ = v___x_213_;
goto _start;
}
else
{
lean_object* v___x_215_; size_t v___x_216_; size_t v___x_217_; size_t v___x_218_; 
v___x_215_ = lean_array_uswap(v___y_208_, v_i_197_, v_k_198_);
v___x_216_ = ((size_t)1ULL);
v___x_217_ = lean_usize_add(v_i_197_, v___x_216_);
v___x_218_ = lean_usize_add(v_k_198_, v___x_216_);
v_as_194_ = v___x_215_;
v_i_197_ = v___x_217_;
v_k_198_ = v___x_218_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg___boxed(lean_object* v_as_241_, lean_object* v_lo_242_, lean_object* v_hi_243_, lean_object* v_i_244_, lean_object* v_k_245_){
_start:
{
size_t v_lo_boxed_246_; size_t v_hi_boxed_247_; size_t v_i_boxed_248_; size_t v_k_boxed_249_; lean_object* v_res_250_; 
v_lo_boxed_246_ = lean_unbox_usize(v_lo_242_);
lean_dec(v_lo_242_);
v_hi_boxed_247_ = lean_unbox_usize(v_hi_243_);
lean_dec(v_hi_243_);
v_i_boxed_248_ = lean_unbox_usize(v_i_244_);
lean_dec(v_i_244_);
v_k_boxed_249_ = lean_unbox_usize(v_k_245_);
lean_dec(v_k_245_);
v_res_250_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg(v_as_241_, v_lo_boxed_246_, v_hi_boxed_247_, v_i_boxed_248_, v_k_boxed_249_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(size_t v_sz_251_, size_t v_i_252_, lean_object* v_bs_253_){
_start:
{
uint8_t v___x_254_; 
v___x_254_ = lean_usize_dec_lt(v_i_252_, v_sz_251_);
if (v___x_254_ == 0)
{
return v_bs_253_;
}
else
{
lean_object* v_v_255_; lean_object* v___x_256_; lean_object* v_bs_x27_257_; lean_object* v___x_258_; lean_object* v___x_259_; size_t v___x_260_; size_t v___x_261_; lean_object* v___x_262_; 
v_v_255_ = lean_array_uget(v_bs_253_, v_i_252_);
v___x_256_ = lean_unsigned_to_nat(0u);
v_bs_x27_257_ = lean_array_uset(v_bs_253_, v_i_252_, v___x_256_);
v___x_258_ = lean_usize_to_nat(v_i_252_);
v___x_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_259_, 0, v_v_255_);
lean_ctor_set(v___x_259_, 1, v___x_258_);
v___x_260_ = ((size_t)1ULL);
v___x_261_ = lean_usize_add(v_i_252_, v___x_260_);
v___x_262_ = lean_array_uset(v_bs_x27_257_, v_i_252_, v___x_259_);
v_i_252_ = v___x_261_;
v_bs_253_ = v___x_262_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg___boxed(lean_object* v_sz_264_, lean_object* v_i_265_, lean_object* v_bs_266_){
_start:
{
size_t v_sz_boxed_267_; size_t v_i_boxed_268_; lean_object* v_res_269_; 
v_sz_boxed_267_ = lean_unbox_usize(v_sz_264_);
lean_dec(v_sz_264_);
v_i_boxed_268_ = lean_unbox_usize(v_i_265_);
lean_dec(v_i_265_);
v_res_269_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(v_sz_boxed_267_, v_i_boxed_268_, v_bs_266_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg(lean_object* v_as_270_, size_t v_lo_271_, size_t v_hi_272_, size_t v_i_273_, size_t v_k_274_){
_start:
{
uint8_t v___x_275_; 
v___x_275_ = lean_usize_dec_lt(v_k_274_, v_hi_272_);
if (v___x_275_ == 0)
{
uint8_t v___x_276_; 
v___x_276_ = lean_usize_dec_eq(v_lo_271_, v_hi_272_);
if (v___x_276_ == 0)
{
lean_object* v_as_277_; uint8_t v___x_278_; 
v_as_277_ = lean_array_uswap(v_as_270_, v_i_273_, v_hi_272_);
v___x_278_ = lean_usize_dec_le(v_hi_272_, v_i_273_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; size_t v___x_280_; size_t v___x_281_; 
v___x_279_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg(v_as_277_, v_lo_271_, v_i_273_, v_lo_271_, v_lo_271_);
v___x_280_ = ((size_t)1ULL);
v___x_281_ = lean_usize_add(v_i_273_, v___x_280_);
v_as_270_ = v___x_279_;
v_lo_271_ = v___x_281_;
v_i_273_ = v___x_281_;
v_k_274_ = v___x_281_;
goto _start;
}
else
{
return v_as_277_;
}
}
else
{
return v_as_270_;
}
}
else
{
lean_object* v___y_284_; uint8_t v___x_296_; 
v___x_296_ = lean_usize_dec_eq(v_k_274_, v_lo_271_);
if (v___x_296_ == 0)
{
v___y_284_ = v_as_270_;
goto v___jp_283_;
}
else
{
size_t v___x_297_; size_t v___x_298_; size_t v___x_299_; size_t v_mid_300_; lean_object* v___y_302_; lean_object* v___y_308_; lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_297_ = lean_usize_sub(v_hi_272_, v_lo_271_);
v___x_298_ = ((size_t)1ULL);
v___x_299_ = lean_usize_shift_right(v___x_297_, v___x_298_);
v_mid_300_ = lean_usize_add(v_lo_271_, v___x_299_);
v___x_313_ = lean_array_uget_borrowed(v_as_270_, v_mid_300_);
v___x_314_ = lean_array_uget_borrowed(v_as_270_, v_lo_271_);
v___x_315_ = l_Lean_sortExprs___lam__1(v___x_313_, v___x_314_);
if (v___x_315_ == 0)
{
v___y_308_ = v_as_270_;
goto v___jp_307_;
}
else
{
lean_object* v___x_316_; 
v___x_316_ = lean_array_uswap(v_as_270_, v_lo_271_, v_mid_300_);
v___y_308_ = v___x_316_;
goto v___jp_307_;
}
v___jp_301_:
{
lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_303_ = lean_array_uget_borrowed(v___y_302_, v_mid_300_);
v___x_304_ = lean_array_uget_borrowed(v___y_302_, v_hi_272_);
v___x_305_ = l_Lean_sortExprs___lam__1(v___x_303_, v___x_304_);
if (v___x_305_ == 0)
{
v___y_284_ = v___y_302_;
goto v___jp_283_;
}
else
{
lean_object* v___x_306_; 
v___x_306_ = lean_array_uswap(v___y_302_, v_mid_300_, v_hi_272_);
v___y_284_ = v___x_306_;
goto v___jp_283_;
}
}
v___jp_307_:
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = lean_array_uget_borrowed(v___y_308_, v_hi_272_);
v___x_310_ = lean_array_uget_borrowed(v___y_308_, v_lo_271_);
v___x_311_ = l_Lean_sortExprs___lam__1(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
v___y_302_ = v___y_308_;
goto v___jp_301_;
}
else
{
lean_object* v___x_312_; 
v___x_312_ = lean_array_uswap(v___y_308_, v_lo_271_, v_hi_272_);
v___y_302_ = v___x_312_;
goto v___jp_301_;
}
}
}
v___jp_283_:
{
lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_285_ = lean_array_uget_borrowed(v___y_284_, v_k_274_);
v___x_286_ = lean_array_uget_borrowed(v___y_284_, v_hi_272_);
v___x_287_ = l_Lean_sortExprs___lam__1(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
size_t v___x_288_; size_t v___x_289_; 
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_k_274_, v___x_288_);
v_as_270_ = v___y_284_;
v_k_274_ = v___x_289_;
goto _start;
}
else
{
lean_object* v___x_291_; size_t v___x_292_; size_t v___x_293_; size_t v___x_294_; 
v___x_291_ = lean_array_uswap(v___y_284_, v_i_273_, v_k_274_);
v___x_292_ = ((size_t)1ULL);
v___x_293_ = lean_usize_add(v_i_273_, v___x_292_);
v___x_294_ = lean_usize_add(v_k_274_, v___x_292_);
v_as_270_ = v___x_291_;
v_i_273_ = v___x_293_;
v_k_274_ = v___x_294_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg___boxed(lean_object* v_as_317_, lean_object* v_lo_318_, lean_object* v_hi_319_, lean_object* v_i_320_, lean_object* v_k_321_){
_start:
{
size_t v_lo_boxed_322_; size_t v_hi_boxed_323_; size_t v_i_boxed_324_; size_t v_k_boxed_325_; lean_object* v_res_326_; 
v_lo_boxed_322_ = lean_unbox_usize(v_lo_318_);
lean_dec(v_lo_318_);
v_hi_boxed_323_ = lean_unbox_usize(v_hi_319_);
lean_dec(v_hi_319_);
v_i_boxed_324_ = lean_unbox_usize(v_i_320_);
lean_dec(v_i_320_);
v_k_boxed_325_ = lean_unbox_usize(v_k_321_);
lean_dec(v_k_321_);
v_res_326_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg(v_as_317_, v_lo_boxed_322_, v_hi_boxed_323_, v_i_boxed_324_, v_k_boxed_325_);
return v_res_326_;
}
}
static lean_object* _init_l_Lean_sortExprs___closed__0(void){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_327_ = lean_box(0);
v___x_328_ = lean_unsigned_to_nat(16u);
v___x_329_ = lean_mk_array(v___x_328_, v___x_327_);
return v___x_329_;
}
}
static lean_object* _init_l_Lean_sortExprs___closed__1(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_330_ = lean_obj_once(&l_Lean_sortExprs___closed__0, &l_Lean_sortExprs___closed__0_once, _init_l_Lean_sortExprs___closed__0);
v___x_331_ = lean_unsigned_to_nat(0u);
v___x_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
lean_ctor_set(v___x_332_, 1, v___x_330_);
return v___x_332_;
}
}
static lean_object* _init_l_Lean_sortExprs___closed__2(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_333_ = lean_obj_once(&l_Lean_sortExprs___closed__1, &l_Lean_sortExprs___closed__1_once, _init_l_Lean_sortExprs___closed__1);
v___x_334_ = lean_unsigned_to_nat(0u);
v___x_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v___x_333_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_sortExprs(lean_object* v_es_338_, uint8_t v_lt_339_){
_start:
{
lean_object* v___y_341_; lean_object* v_snd_342_; lean_object* v___y_348_; size_t v_sz_358_; size_t v___x_359_; lean_object* v_es_360_; 
v_sz_358_ = lean_array_size(v_es_338_);
v___x_359_ = ((size_t)0ULL);
v_es_360_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(v_sz_358_, v___x_359_, v_es_338_);
if (v_lt_339_ == 0)
{
lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_361_ = lean_array_get_size(v_es_360_);
v___x_362_ = lean_unsigned_to_nat(0u);
v___x_363_ = lean_nat_dec_eq(v___x_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___f_364_; lean_object* v___y_366_; lean_object* v___y_367_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___y_378_; uint8_t v___x_380_; 
v___f_364_ = ((lean_object*)(l_Lean_sortExprs___closed__3));
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_sub(v___x_361_, v___x_375_);
v___x_380_ = lean_nat_dec_le(v___x_362_, v___x_376_);
if (v___x_380_ == 0)
{
lean_inc(v___x_376_);
v___y_378_ = v___x_376_;
goto v___jp_377_;
}
else
{
v___y_378_ = v___x_362_;
goto v___jp_377_;
}
v___jp_365_:
{
size_t v___x_368_; lean_object* v___x_369_; uint8_t v___x_370_; 
v___x_368_ = lean_usize_of_nat(v___x_361_);
v___x_369_ = lean_usize_to_nat(v___x_368_);
v___x_370_ = lean_nat_dec_eq(v___x_369_, v___x_361_);
lean_dec(v___x_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; 
v___x_371_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_364_, v___x_361_, v_es_360_, v___y_366_, v___y_367_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_367_);
v___y_348_ = v___x_371_;
goto v___jp_347_;
}
else
{
size_t v_lo_372_; size_t v_hi_373_; lean_object* v___x_374_; 
v_lo_372_ = lean_usize_of_nat(v___y_366_);
lean_dec(v___y_366_);
v_hi_373_ = lean_usize_of_nat(v___y_367_);
lean_dec(v___y_367_);
v___x_374_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg(v_es_360_, v_lo_372_, v_hi_373_, v_lo_372_, v_lo_372_);
v___y_348_ = v___x_374_;
goto v___jp_347_;
}
}
v___jp_377_:
{
uint8_t v___x_379_; 
v___x_379_ = lean_nat_dec_le(v___y_378_, v___x_376_);
if (v___x_379_ == 0)
{
lean_dec(v___x_376_);
lean_inc(v___y_378_);
v___y_366_ = v___y_378_;
v___y_367_ = v___y_378_;
goto v___jp_365_;
}
else
{
v___y_366_ = v___y_378_;
v___y_367_ = v___x_376_;
goto v___jp_365_;
}
}
}
else
{
v___y_348_ = v_es_360_;
goto v___jp_347_;
}
}
else
{
lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_381_ = lean_array_get_size(v_es_360_);
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = lean_nat_dec_eq(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___f_384_; lean_object* v___y_386_; lean_object* v___y_387_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___y_398_; uint8_t v___x_400_; 
v___f_384_ = ((lean_object*)(l_Lean_sortExprs___closed__4));
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_nat_sub(v___x_381_, v___x_395_);
v___x_400_ = lean_nat_dec_le(v___x_382_, v___x_396_);
if (v___x_400_ == 0)
{
lean_inc(v___x_396_);
v___y_398_ = v___x_396_;
goto v___jp_397_;
}
else
{
v___y_398_ = v___x_382_;
goto v___jp_397_;
}
v___jp_385_:
{
size_t v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_388_ = lean_usize_of_nat(v___x_381_);
v___x_389_ = lean_usize_to_nat(v___x_388_);
v___x_390_ = lean_nat_dec_eq(v___x_389_, v___x_381_);
lean_dec(v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; 
v___x_391_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_384_, v___x_381_, v_es_360_, v___y_386_, v___y_387_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_387_);
v___y_348_ = v___x_391_;
goto v___jp_347_;
}
else
{
size_t v_lo_392_; size_t v_hi_393_; lean_object* v___x_394_; 
v_lo_392_ = lean_usize_of_nat(v___y_386_);
lean_dec(v___y_386_);
v_hi_393_ = lean_usize_of_nat(v___y_387_);
lean_dec(v___y_387_);
v___x_394_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg(v_es_360_, v_lo_392_, v_hi_393_, v_lo_392_, v_lo_392_);
v___y_348_ = v___x_394_;
goto v___jp_347_;
}
}
v___jp_397_:
{
uint8_t v___x_399_; 
v___x_399_ = lean_nat_dec_le(v___y_398_, v___x_396_);
if (v___x_399_ == 0)
{
lean_dec(v___x_396_);
lean_inc(v___y_398_);
v___y_386_ = v___y_398_;
v___y_387_ = v___y_398_;
goto v___jp_385_;
}
else
{
v___y_386_ = v___y_398_;
v___y_387_ = v___x_396_;
goto v___jp_385_;
}
}
}
else
{
v___y_348_ = v_es_360_;
goto v___jp_347_;
}
}
v___jp_340_:
{
size_t v_sz_343_; size_t v___x_344_; lean_object* v_es_345_; lean_object* v___x_346_; 
v_sz_343_ = lean_array_size(v___y_341_);
v___x_344_ = ((size_t)0ULL);
v_es_345_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(v_sz_343_, v___x_344_, v___y_341_);
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v_es_345_);
lean_ctor_set(v___x_346_, 1, v_snd_342_);
return v___x_346_;
}
v___jp_347_:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_349_ = lean_unsigned_to_nat(0u);
v___x_350_ = lean_obj_once(&l_Lean_sortExprs___closed__1, &l_Lean_sortExprs___closed__1_once, _init_l_Lean_sortExprs___closed__1);
v___x_351_ = lean_array_get_size(v___y_348_);
v___x_352_ = lean_nat_dec_lt(v___x_349_, v___x_351_);
if (v___x_352_ == 0)
{
v___y_341_ = v___y_348_;
v_snd_342_ = v___x_350_;
goto v___jp_340_;
}
else
{
lean_object* v___x_353_; size_t v___x_354_; size_t v___x_355_; lean_object* v___x_356_; lean_object* v_snd_357_; 
v___x_353_ = lean_obj_once(&l_Lean_sortExprs___closed__2, &l_Lean_sortExprs___closed__2_once, _init_l_Lean_sortExprs___closed__2);
v___x_354_ = ((size_t)0ULL);
v___x_355_ = lean_usize_of_nat(v___x_351_);
v___x_356_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(v___y_348_, v___x_354_, v___x_355_, v___x_353_);
v_snd_357_ = lean_ctor_get(v___x_356_, 1);
lean_inc(v_snd_357_);
lean_dec_ref(v___x_356_);
v___y_341_ = v___y_348_;
v_snd_342_ = v_snd_357_;
goto v___jp_340_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_sortExprs___boxed(lean_object* v_es_401_, lean_object* v_lt_402_){
_start:
{
uint8_t v_lt_boxed_403_; lean_object* v_res_404_; 
v_lt_boxed_403_ = lean_unbox(v_lt_402_);
v_res_404_ = l_Lean_sortExprs(v_es_401_, v_lt_boxed_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0(lean_object* v_00_u03b2_405_, lean_object* v_m_406_, lean_object* v_a_407_, lean_object* v_b_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(v_m_406_, v_a_407_, v_b_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3(lean_object* v_as_410_, size_t v_sz_411_, size_t v_i_412_, lean_object* v_bs_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(v_sz_411_, v_i_412_, v_bs_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___boxed(lean_object* v_as_415_, lean_object* v_sz_416_, lean_object* v_i_417_, lean_object* v_bs_418_){
_start:
{
size_t v_sz_boxed_419_; size_t v_i_boxed_420_; lean_object* v_res_421_; 
v_sz_boxed_419_ = lean_unbox_usize(v_sz_416_);
lean_dec(v_sz_416_);
v_i_boxed_420_ = lean_unbox_usize(v_i_417_);
lean_dec(v_i_417_);
v_res_421_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3(v_as_415_, v_sz_boxed_419_, v_i_boxed_420_, v_bs_418_);
lean_dec_ref(v_as_415_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4(lean_object* v_n_422_, lean_object* v_as_423_, size_t v_lo_424_, size_t v_hi_425_, size_t v_i_426_, size_t v_k_427_, lean_object* v_hli_428_, lean_object* v_hik_429_, lean_object* v_hkh_430_, lean_object* v_hhn_431_){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___redArg(v_as_423_, v_lo_424_, v_hi_425_, v_i_426_, v_k_427_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4___boxed(lean_object* v_n_433_, lean_object* v_as_434_, lean_object* v_lo_435_, lean_object* v_hi_436_, lean_object* v_i_437_, lean_object* v_k_438_, lean_object* v_hli_439_, lean_object* v_hik_440_, lean_object* v_hkh_441_, lean_object* v_hhn_442_){
_start:
{
size_t v_lo_boxed_443_; size_t v_hi_boxed_444_; size_t v_i_boxed_445_; size_t v_k_boxed_446_; lean_object* v_res_447_; 
v_lo_boxed_443_ = lean_unbox_usize(v_lo_435_);
lean_dec(v_lo_435_);
v_hi_boxed_444_ = lean_unbox_usize(v_hi_436_);
lean_dec(v_hi_436_);
v_i_boxed_445_ = lean_unbox_usize(v_i_437_);
lean_dec(v_i_437_);
v_k_boxed_446_ = lean_unbox_usize(v_k_438_);
lean_dec(v_k_438_);
v_res_447_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__4(v_n_433_, v_as_434_, v_lo_boxed_443_, v_hi_boxed_444_, v_i_boxed_445_, v_k_boxed_446_, v_hli_439_, v_hik_440_, v_hkh_441_, v_hhn_442_);
lean_dec(v_n_433_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5(lean_object* v_n_448_, lean_object* v_as_449_, size_t v_lo_450_, size_t v_hi_451_, size_t v_i_452_, size_t v_k_453_, lean_object* v_hli_454_, lean_object* v_hik_455_, lean_object* v_hkh_456_, lean_object* v_hhn_457_){
_start:
{
lean_object* v___x_458_; 
v___x_458_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___redArg(v_as_449_, v_lo_450_, v_hi_451_, v_i_452_, v_k_453_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5___boxed(lean_object* v_n_459_, lean_object* v_as_460_, lean_object* v_lo_461_, lean_object* v_hi_462_, lean_object* v_i_463_, lean_object* v_k_464_, lean_object* v_hli_465_, lean_object* v_hik_466_, lean_object* v_hkh_467_, lean_object* v_hhn_468_){
_start:
{
size_t v_lo_boxed_469_; size_t v_hi_boxed_470_; size_t v_i_boxed_471_; size_t v_k_boxed_472_; lean_object* v_res_473_; 
v_lo_boxed_469_ = lean_unbox_usize(v_lo_461_);
lean_dec(v_lo_461_);
v_hi_boxed_470_ = lean_unbox_usize(v_hi_462_);
lean_dec(v_hi_462_);
v_i_boxed_471_ = lean_unbox_usize(v_i_463_);
lean_dec(v_i_463_);
v_k_boxed_472_ = lean_unbox_usize(v_k_464_);
lean_dec(v_k_464_);
v_res_473_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_sortExprs_spec__5(v_n_459_, v_as_460_, v_lo_boxed_469_, v_hi_boxed_470_, v_i_boxed_471_, v_k_boxed_472_, v_hli_465_, v_hik_466_, v_hkh_467_, v_hhn_468_);
lean_dec(v_n_459_);
return v_res_473_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0(lean_object* v_00_u03b2_474_, lean_object* v_a_475_, lean_object* v_x_476_){
_start:
{
uint8_t v___x_477_; 
v___x_477_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(v_a_475_, v_x_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___boxed(lean_object* v_00_u03b2_478_, lean_object* v_a_479_, lean_object* v_x_480_){
_start:
{
uint8_t v_res_481_; lean_object* v_r_482_; 
v_res_481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0(v_00_u03b2_478_, v_a_479_, v_x_480_);
lean_dec(v_x_480_);
lean_dec(v_a_479_);
v_r_482_ = lean_box(v_res_481_);
return v_r_482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1(lean_object* v_00_u03b2_483_, lean_object* v_data_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(v_data_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2(lean_object* v_00_u03b2_486_, lean_object* v_a_487_, lean_object* v_b_488_, lean_object* v_x_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(v_a_487_, v_b_488_, v_x_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_491_, lean_object* v_i_492_, lean_object* v_source_493_, lean_object* v_target_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(v_i_492_, v_source_493_, v_target_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8(lean_object* v_00_u03b2_496_, lean_object* v_x_497_, lean_object* v_x_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(v_x_497_, v_x_498_);
return v___x_499_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_SortExprs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_SortExprs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_SortExprs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_SortExprs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_SortExprs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_SortExprs(builtin);
}
#ifdef __cplusplus
}
#endif
