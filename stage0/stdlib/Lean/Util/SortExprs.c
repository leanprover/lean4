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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_lt(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_sortExprs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_sortExprs___closed__0;
static lean_once_cell_t l_Lean_sortExprs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_sortExprs___closed__1;
static lean_once_cell_t l_Lean_sortExprs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_sortExprs___closed__2;
LEAN_EXPORT lean_object* l_Lean_sortExprs(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_sortExprs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(size_t v_sz_1_, size_t v_i_2_, lean_object* v_bs_3_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = lean_usize_dec_lt(v_i_2_, v_sz_1_);
if (v___x_4_ == 0)
{
return v_bs_3_;
}
else
{
lean_object* v_v_5_; lean_object* v_fst_6_; lean_object* v___x_7_; lean_object* v_bs_x27_8_; size_t v___x_9_; size_t v___x_10_; lean_object* v___x_11_; 
v_v_5_ = lean_array_uget_borrowed(v_bs_3_, v_i_2_);
v_fst_6_ = lean_ctor_get(v_v_5_, 0);
lean_inc(v_fst_6_);
v___x_7_ = lean_unsigned_to_nat(0u);
v_bs_x27_8_ = lean_array_uset(v_bs_3_, v_i_2_, v___x_7_);
v___x_9_ = ((size_t)1ULL);
v___x_10_ = lean_usize_add(v_i_2_, v___x_9_);
v___x_11_ = lean_array_uset(v_bs_x27_8_, v_i_2_, v_fst_6_);
v_i_2_ = v___x_10_;
v_bs_3_ = v___x_11_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1___boxed(lean_object* v_sz_13_, lean_object* v_i_14_, lean_object* v_bs_15_){
_start:
{
size_t v_sz_boxed_16_; size_t v_i_boxed_17_; lean_object* v_res_18_; 
v_sz_boxed_16_ = lean_unbox_usize(v_sz_13_);
lean_dec(v_sz_13_);
v_i_boxed_17_ = lean_unbox_usize(v_i_14_);
lean_dec(v_i_14_);
v_res_18_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(v_sz_boxed_16_, v_i_boxed_17_, v_bs_15_);
return v_res_18_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0(lean_object* v_x_19_, lean_object* v_x_20_){
_start:
{
lean_object* v_fst_21_; lean_object* v_fst_22_; uint8_t v___x_23_; 
v_fst_21_ = lean_ctor_get(v_x_19_, 0);
v_fst_22_ = lean_ctor_get(v_x_20_, 0);
v___x_23_ = lean_expr_lt(v_fst_22_, v_fst_21_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0___boxed(lean_object* v_x_24_, lean_object* v_x_25_){
_start:
{
uint8_t v_res_26_; lean_object* v_r_27_; 
v_res_26_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0(v_x_24_, v_x_25_);
lean_dec_ref(v_x_25_);
lean_dec_ref(v_x_24_);
v_r_27_ = lean_box(v_res_26_);
return v_r_27_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg(lean_object* v_hi_28_, lean_object* v_pivot_29_, lean_object* v_as_30_, lean_object* v_i_31_, lean_object* v_k_32_){
_start:
{
uint8_t v___x_33_; 
v___x_33_ = lean_nat_dec_lt(v_k_32_, v_hi_28_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; lean_object* v___x_35_; 
lean_dec(v_k_32_);
v___x_34_ = lean_array_fswap(v_as_30_, v_i_31_, v_hi_28_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_i_31_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
return v___x_35_;
}
else
{
lean_object* v___x_36_; lean_object* v_fst_37_; lean_object* v_fst_38_; uint8_t v___x_39_; 
v___x_36_ = lean_array_fget_borrowed(v_as_30_, v_k_32_);
v_fst_37_ = lean_ctor_get(v___x_36_, 0);
v_fst_38_ = lean_ctor_get(v_pivot_29_, 0);
v___x_39_ = lean_expr_lt(v_fst_38_, v_fst_37_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_40_ = lean_unsigned_to_nat(1u);
v___x_41_ = lean_nat_add(v_k_32_, v___x_40_);
lean_dec(v_k_32_);
v_k_32_ = v___x_41_;
goto _start;
}
else
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_43_ = lean_array_fswap(v_as_30_, v_i_31_, v_k_32_);
v___x_44_ = lean_unsigned_to_nat(1u);
v___x_45_ = lean_nat_add(v_i_31_, v___x_44_);
lean_dec(v_i_31_);
v___x_46_ = lean_nat_add(v_k_32_, v___x_44_);
lean_dec(v_k_32_);
v_as_30_ = v___x_43_;
v_i_31_ = v___x_45_;
v_k_32_ = v___x_46_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg___boxed(lean_object* v_hi_48_, lean_object* v_pivot_49_, lean_object* v_as_50_, lean_object* v_i_51_, lean_object* v_k_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg(v_hi_48_, v_pivot_49_, v_as_50_, v_i_51_, v_k_52_);
lean_dec_ref(v_pivot_49_);
lean_dec(v_hi_48_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg(lean_object* v_n_54_, lean_object* v_as_55_, lean_object* v_lo_56_, lean_object* v_hi_57_){
_start:
{
lean_object* v___y_59_; uint8_t v___x_69_; 
v___x_69_ = lean_nat_dec_lt(v_lo_56_, v_hi_57_);
if (v___x_69_ == 0)
{
lean_dec(v_lo_56_);
return v_as_55_;
}
else
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v_mid_72_; lean_object* v___y_74_; lean_object* v___y_80_; lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_70_ = lean_nat_add(v_lo_56_, v_hi_57_);
v___x_71_ = lean_unsigned_to_nat(1u);
v_mid_72_ = lean_nat_shiftr(v___x_70_, v___x_71_);
lean_dec(v___x_70_);
v___x_85_ = lean_array_fget_borrowed(v_as_55_, v_mid_72_);
v___x_86_ = lean_array_fget_borrowed(v_as_55_, v_lo_56_);
v___x_87_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0(v___x_85_, v___x_86_);
if (v___x_87_ == 0)
{
v___y_80_ = v_as_55_;
goto v___jp_79_;
}
else
{
lean_object* v___x_88_; 
v___x_88_ = lean_array_fswap(v_as_55_, v_lo_56_, v_mid_72_);
v___y_80_ = v___x_88_;
goto v___jp_79_;
}
v___jp_73_:
{
lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_75_ = lean_array_fget_borrowed(v___y_74_, v_mid_72_);
v___x_76_ = lean_array_fget_borrowed(v___y_74_, v_hi_57_);
v___x_77_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0(v___x_75_, v___x_76_);
if (v___x_77_ == 0)
{
lean_dec(v_mid_72_);
v___y_59_ = v___y_74_;
goto v___jp_58_;
}
else
{
lean_object* v___x_78_; 
v___x_78_ = lean_array_fswap(v___y_74_, v_mid_72_, v_hi_57_);
lean_dec(v_mid_72_);
v___y_59_ = v___x_78_;
goto v___jp_58_;
}
}
v___jp_79_:
{
lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_81_ = lean_array_fget_borrowed(v___y_80_, v_hi_57_);
v___x_82_ = lean_array_fget_borrowed(v___y_80_, v_lo_56_);
v___x_83_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___lam__0(v___x_81_, v___x_82_);
if (v___x_83_ == 0)
{
v___y_74_ = v___y_80_;
goto v___jp_73_;
}
else
{
lean_object* v___x_84_; 
v___x_84_ = lean_array_fswap(v___y_80_, v_lo_56_, v_hi_57_);
v___y_74_ = v___x_84_;
goto v___jp_73_;
}
}
}
v___jp_58_:
{
lean_object* v_pivot_60_; lean_object* v___x_61_; lean_object* v_fst_62_; lean_object* v_snd_63_; uint8_t v___x_64_; 
v_pivot_60_ = lean_array_fget(v___y_59_, v_hi_57_);
lean_inc_n(v_lo_56_, 2);
v___x_61_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg(v_hi_57_, v_pivot_60_, v___y_59_, v_lo_56_, v_lo_56_);
lean_dec(v_pivot_60_);
v_fst_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_fst_62_);
v_snd_63_ = lean_ctor_get(v___x_61_, 1);
lean_inc(v_snd_63_);
lean_dec_ref(v___x_61_);
v___x_64_ = lean_nat_dec_le(v_hi_57_, v_fst_62_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg(v_n_54_, v_snd_63_, v_lo_56_, v_fst_62_);
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = lean_nat_add(v_fst_62_, v___x_66_);
lean_dec(v_fst_62_);
v_as_55_ = v___x_65_;
v_lo_56_ = v___x_67_;
goto _start;
}
else
{
lean_dec(v_fst_62_);
lean_dec(v_lo_56_);
return v_snd_63_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg___boxed(lean_object* v_n_89_, lean_object* v_as_90_, lean_object* v_lo_91_, lean_object* v_hi_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg(v_n_89_, v_as_90_, v_lo_91_, v_hi_92_);
lean_dec(v_hi_92_);
lean_dec(v_n_89_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(lean_object* v_a_94_, lean_object* v_b_95_, lean_object* v_x_96_){
_start:
{
if (!lean_is_scalar(v_x_96_))
{
lean_object* v_key_97_; lean_object* v_value_98_; lean_object* v_tail_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_111_; 
v_key_97_ = lean_ctor_get(v_x_96_, 0);
v_value_98_ = lean_ctor_get(v_x_96_, 1);
v_tail_99_ = lean_ctor_get(v_x_96_, 2);
v_isSharedCheck_111_ = !lean_is_exclusive(v_x_96_);
if (v_isSharedCheck_111_ == 0)
{
v___x_101_ = v_x_96_;
v_isShared_102_ = v_isSharedCheck_111_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_tail_99_);
lean_inc(v_value_98_);
lean_inc(v_key_97_);
lean_dec(v_x_96_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_111_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
uint8_t v___x_103_; 
v___x_103_ = lean_nat_dec_eq(v_key_97_, v_a_94_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; lean_object* v___x_106_; 
v___x_104_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(v_a_94_, v_b_95_, v_tail_99_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 2, v___x_104_);
v___x_106_ = v___x_101_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_key_97_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_value_98_);
lean_ctor_set(v_reuseFailAlloc_107_, 2, v___x_104_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
else
{
lean_object* v___x_109_; 
lean_dec(v_value_98_);
lean_dec(v_key_97_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 1, v_b_95_);
lean_ctor_set(v___x_101_, 0, v_a_94_);
v___x_109_ = v___x_101_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v_a_94_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v_b_95_);
lean_ctor_set(v_reuseFailAlloc_110_, 2, v_tail_99_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
}
}
else
{
lean_dec(v_b_95_);
lean_dec(v_a_94_);
return v_x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(lean_object* v_x_112_, lean_object* v_x_113_){
_start:
{
if (!lean_is_scalar(v_x_113_))
{
lean_object* v_key_114_; lean_object* v_value_115_; lean_object* v_tail_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_139_; 
v_key_114_ = lean_ctor_get(v_x_113_, 0);
v_value_115_ = lean_ctor_get(v_x_113_, 1);
v_tail_116_ = lean_ctor_get(v_x_113_, 2);
v_isSharedCheck_139_ = !lean_is_exclusive(v_x_113_);
if (v_isSharedCheck_139_ == 0)
{
v___x_118_ = v_x_113_;
v_isShared_119_ = v_isSharedCheck_139_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_tail_116_);
lean_inc(v_value_115_);
lean_inc(v_key_114_);
lean_dec(v_x_113_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_139_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___x_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v_fold_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; lean_object* v___x_133_; lean_object* v___x_135_; 
v___x_120_ = lean_array_get_size(v_x_112_);
v___x_121_ = lean_uint64_of_nat(v_key_114_);
v___x_122_ = 32ULL;
v___x_123_ = lean_uint64_shift_right(v___x_121_, v___x_122_);
v_fold_124_ = lean_uint64_xor(v___x_121_, v___x_123_);
v___x_125_ = 16ULL;
v___x_126_ = lean_uint64_shift_right(v_fold_124_, v___x_125_);
v___x_127_ = lean_uint64_xor(v_fold_124_, v___x_126_);
v___x_128_ = lean_uint64_to_usize(v___x_127_);
v___x_129_ = lean_usize_of_nat(v___x_120_);
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_sub(v___x_129_, v___x_130_);
v___x_132_ = lean_usize_land(v___x_128_, v___x_131_);
v___x_133_ = lean_array_uget_borrowed(v_x_112_, v___x_132_);
lean_inc(v___x_133_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 2, v___x_133_);
v___x_135_ = v___x_118_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_key_114_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v_value_115_);
lean_ctor_set(v_reuseFailAlloc_138_, 2, v___x_133_);
v___x_135_ = v_reuseFailAlloc_138_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
lean_object* v___x_136_; 
v___x_136_ = lean_array_uset(v_x_112_, v___x_132_, v___x_135_);
v_x_112_ = v___x_136_;
v_x_113_ = v_tail_116_;
goto _start;
}
}
}
else
{
return v_x_112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(lean_object* v_i_140_, lean_object* v_source_141_, lean_object* v_target_142_){
_start:
{
lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_143_ = lean_array_get_size(v_source_141_);
v___x_144_ = lean_nat_dec_lt(v_i_140_, v___x_143_);
if (v___x_144_ == 0)
{
lean_dec_ref(v_source_141_);
lean_dec(v_i_140_);
return v_target_142_;
}
else
{
lean_object* v_xs_145_; lean_object* v_es_146_; lean_object* v___x_147_; lean_object* v_source_148_; lean_object* v_target_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v_xs_145_ = lean_ensure_exclusive_array(v_source_141_);
v_es_146_ = lean_array_fget_borrowed(v_xs_145_, v_i_140_);
v___x_147_ = lean_box(0);
v_source_148_ = lean_array_fset_exclusive_no_dec(v_xs_145_, v_i_140_, v___x_147_);
v_target_149_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(v_target_142_, v_es_146_);
v___x_150_ = lean_unsigned_to_nat(1u);
v___x_151_ = lean_nat_add(v_i_140_, v___x_150_);
lean_dec(v_i_140_);
v_i_140_ = v___x_151_;
v_source_141_ = v_source_148_;
v_target_142_ = v_target_149_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(lean_object* v_data_153_){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v_nbuckets_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_154_ = lean_array_get_size(v_data_153_);
v___x_155_ = lean_unsigned_to_nat(2u);
v_nbuckets_156_ = lean_nat_mul(v___x_154_, v___x_155_);
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = lean_box(0);
v___x_159_ = lean_mk_array(v_nbuckets_156_, v___x_158_);
v___x_160_ = lean_array_propagate_mark(v_data_153_, v___x_159_);
v___x_161_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(v___x_157_, v_data_153_, v___x_160_);
return v___x_161_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(lean_object* v_a_162_, lean_object* v_x_163_){
_start:
{
if (!lean_is_scalar(v_x_163_))
{
lean_object* v_key_165_; lean_object* v_tail_166_; uint8_t v___x_167_; 
v_key_165_ = lean_ctor_get(v_x_163_, 0);
v_tail_166_ = lean_ctor_get(v_x_163_, 2);
v___x_167_ = lean_nat_dec_eq(v_key_165_, v_a_162_);
if (v___x_167_ == 0)
{
v_x_163_ = v_tail_166_;
goto _start;
}
else
{
return v___x_167_;
}
}
else
{
uint8_t v___x_164_; 
v___x_164_ = 0;
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg___boxed(lean_object* v_a_169_, lean_object* v_x_170_){
_start:
{
uint8_t v_res_171_; lean_object* v_r_172_; 
v_res_171_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(v_a_169_, v_x_170_);
lean_dec(v_x_170_);
lean_dec(v_a_169_);
v_r_172_ = lean_box(v_res_171_);
return v_r_172_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(lean_object* v_m_173_, lean_object* v_a_174_, lean_object* v_b_175_){
_start:
{
lean_object* v_size_176_; lean_object* v_buckets_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_220_; 
v_size_176_ = lean_ctor_get(v_m_173_, 0);
v_buckets_177_ = lean_ctor_get(v_m_173_, 1);
v_isSharedCheck_220_ = !lean_is_exclusive(v_m_173_);
if (v_isSharedCheck_220_ == 0)
{
v___x_179_ = v_m_173_;
v_isShared_180_ = v_isSharedCheck_220_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_buckets_177_);
lean_inc(v_size_176_);
lean_dec(v_m_173_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_220_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; uint64_t v___x_184_; uint64_t v_fold_185_; uint64_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; size_t v___x_189_; size_t v___x_190_; size_t v___x_191_; size_t v___x_192_; size_t v___x_193_; lean_object* v_bkt_194_; uint8_t v___x_195_; 
v___x_181_ = lean_array_get_size(v_buckets_177_);
v___x_182_ = lean_uint64_of_nat(v_a_174_);
v___x_183_ = 32ULL;
v___x_184_ = lean_uint64_shift_right(v___x_182_, v___x_183_);
v_fold_185_ = lean_uint64_xor(v___x_182_, v___x_184_);
v___x_186_ = 16ULL;
v___x_187_ = lean_uint64_shift_right(v_fold_185_, v___x_186_);
v___x_188_ = lean_uint64_xor(v_fold_185_, v___x_187_);
v___x_189_ = lean_uint64_to_usize(v___x_188_);
v___x_190_ = lean_usize_of_nat(v___x_181_);
v___x_191_ = ((size_t)1ULL);
v___x_192_ = lean_usize_sub(v___x_190_, v___x_191_);
v___x_193_ = lean_usize_land(v___x_189_, v___x_192_);
v_bkt_194_ = lean_array_uget_borrowed(v_buckets_177_, v___x_193_);
v___x_195_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(v_a_174_, v_bkt_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; lean_object* v_size_x27_197_; lean_object* v___x_198_; lean_object* v_buckets_x27_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_196_ = lean_unsigned_to_nat(1u);
v_size_x27_197_ = lean_nat_add(v_size_176_, v___x_196_);
lean_dec(v_size_176_);
lean_inc(v_bkt_194_);
v___x_198_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_198_, 0, v_a_174_);
lean_ctor_set(v___x_198_, 1, v_b_175_);
lean_ctor_set(v___x_198_, 2, v_bkt_194_);
v_buckets_x27_199_ = lean_array_uset(v_buckets_177_, v___x_193_, v___x_198_);
v___x_200_ = lean_unsigned_to_nat(4u);
v___x_201_ = lean_nat_mul(v_size_x27_197_, v___x_200_);
v___x_202_ = lean_unsigned_to_nat(3u);
v___x_203_ = lean_nat_div(v___x_201_, v___x_202_);
lean_dec(v___x_201_);
v___x_204_ = lean_array_get_size(v_buckets_x27_199_);
v___x_205_ = lean_nat_dec_le(v___x_203_, v___x_204_);
lean_dec(v___x_203_);
if (v___x_205_ == 0)
{
lean_object* v_val_206_; lean_object* v___x_208_; 
v_val_206_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(v_buckets_x27_199_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v_val_206_);
lean_ctor_set(v___x_179_, 0, v_size_x27_197_);
v___x_208_ = v___x_179_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_size_x27_197_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_val_206_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
else
{
lean_object* v___x_211_; 
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v_buckets_x27_199_);
lean_ctor_set(v___x_179_, 0, v_size_x27_197_);
v___x_211_ = v___x_179_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_size_x27_197_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_buckets_x27_199_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
else
{
lean_object* v___x_213_; lean_object* v_buckets_x27_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_218_; 
lean_inc(v_bkt_194_);
v___x_213_ = lean_box(0);
v_buckets_x27_214_ = lean_array_uset(v_buckets_177_, v___x_193_, v___x_213_);
v___x_215_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(v_a_174_, v_b_175_, v_bkt_194_);
v___x_216_ = lean_array_uset(v_buckets_x27_214_, v___x_193_, v___x_215_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 1, v___x_216_);
v___x_218_ = v___x_179_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_size_176_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v___x_216_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(lean_object* v_as_221_, size_t v_i_222_, size_t v_stop_223_, lean_object* v_b_224_){
_start:
{
uint8_t v___x_225_; 
v___x_225_ = lean_usize_dec_eq(v_i_222_, v_stop_223_);
if (v___x_225_ == 0)
{
lean_object* v_fst_226_; lean_object* v_snd_227_; lean_object* v___x_228_; lean_object* v_snd_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_242_; 
v_fst_226_ = lean_ctor_get(v_b_224_, 0);
lean_inc(v_fst_226_);
v_snd_227_ = lean_ctor_get(v_b_224_, 1);
lean_inc(v_snd_227_);
lean_dec_ref(v_b_224_);
v___x_228_ = lean_array_uget(v_as_221_, v_i_222_);
v_snd_229_ = lean_ctor_get(v___x_228_, 1);
v_isSharedCheck_242_ = !lean_is_exclusive(v___x_228_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v___x_228_, 0);
lean_dec(v_unused_243_);
v___x_231_ = v___x_228_;
v_isShared_232_ = v_isSharedCheck_242_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_snd_229_);
lean_dec(v___x_228_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_242_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_233_ = lean_unsigned_to_nat(1u);
v___x_234_ = lean_nat_add(v_fst_226_, v___x_233_);
v___x_235_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(v_snd_227_, v_snd_229_, v_fst_226_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 1, v___x_235_);
lean_ctor_set(v___x_231_, 0, v___x_234_);
v___x_237_ = v___x_231_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v___x_235_);
v___x_237_ = v_reuseFailAlloc_241_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
size_t v___x_238_; size_t v___x_239_; 
v___x_238_ = ((size_t)1ULL);
v___x_239_ = lean_usize_add(v_i_222_, v___x_238_);
v_i_222_ = v___x_239_;
v_b_224_ = v___x_237_;
goto _start;
}
}
}
else
{
return v_b_224_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2___boxed(lean_object* v_as_244_, lean_object* v_i_245_, lean_object* v_stop_246_, lean_object* v_b_247_){
_start:
{
size_t v_i_boxed_248_; size_t v_stop_boxed_249_; lean_object* v_res_250_; 
v_i_boxed_248_ = lean_unbox_usize(v_i_245_);
lean_dec(v_i_245_);
v_stop_boxed_249_ = lean_unbox_usize(v_stop_246_);
lean_dec(v_stop_246_);
v_res_250_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(v_as_244_, v_i_boxed_248_, v_stop_boxed_249_, v_b_247_);
lean_dec_ref(v_as_244_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg(lean_object* v_hi_270_, lean_object* v_pivot_271_, lean_object* v_as_272_, lean_object* v_i_273_, lean_object* v_k_274_){
_start:
{
uint8_t v___x_275_; 
v___x_275_ = lean_nat_dec_lt(v_k_274_, v_hi_270_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec(v_k_274_);
v___x_276_ = lean_array_fswap(v_as_272_, v_i_273_, v_hi_270_);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v_i_273_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
return v___x_277_;
}
else
{
lean_object* v___x_278_; lean_object* v_fst_279_; lean_object* v_fst_280_; uint8_t v___x_281_; 
v___x_278_ = lean_array_fget_borrowed(v_as_272_, v_k_274_);
v_fst_279_ = lean_ctor_get(v___x_278_, 0);
v_fst_280_ = lean_ctor_get(v_pivot_271_, 0);
v___x_281_ = lean_expr_lt(v_fst_279_, v_fst_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_unsigned_to_nat(1u);
v___x_283_ = lean_nat_add(v_k_274_, v___x_282_);
lean_dec(v_k_274_);
v_k_274_ = v___x_283_;
goto _start;
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_285_ = lean_array_fswap(v_as_272_, v_i_273_, v_k_274_);
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_nat_add(v_i_273_, v___x_286_);
lean_dec(v_i_273_);
v___x_288_ = lean_nat_add(v_k_274_, v___x_286_);
lean_dec(v_k_274_);
v_as_272_ = v___x_285_;
v_i_273_ = v___x_287_;
v_k_274_ = v___x_288_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg___boxed(lean_object* v_hi_290_, lean_object* v_pivot_291_, lean_object* v_as_292_, lean_object* v_i_293_, lean_object* v_k_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg(v_hi_290_, v_pivot_291_, v_as_292_, v_i_293_, v_k_294_);
lean_dec_ref(v_pivot_291_);
lean_dec(v_hi_290_);
return v_res_295_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0(lean_object* v_x_296_, lean_object* v_x_297_){
_start:
{
lean_object* v_fst_298_; lean_object* v_fst_299_; uint8_t v___x_300_; 
v_fst_298_ = lean_ctor_get(v_x_296_, 0);
v_fst_299_ = lean_ctor_get(v_x_297_, 0);
v___x_300_ = lean_expr_lt(v_fst_298_, v_fst_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0___boxed(lean_object* v_x_301_, lean_object* v_x_302_){
_start:
{
uint8_t v_res_303_; lean_object* v_r_304_; 
v_res_303_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0(v_x_301_, v_x_302_);
lean_dec_ref(v_x_302_);
lean_dec_ref(v_x_301_);
v_r_304_ = lean_box(v_res_303_);
return v_r_304_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg(lean_object* v_n_305_, lean_object* v_as_306_, lean_object* v_lo_307_, lean_object* v_hi_308_){
_start:
{
lean_object* v___y_310_; uint8_t v___x_320_; 
v___x_320_ = lean_nat_dec_lt(v_lo_307_, v_hi_308_);
if (v___x_320_ == 0)
{
lean_dec(v_lo_307_);
return v_as_306_;
}
else
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v_mid_323_; lean_object* v___y_325_; lean_object* v___y_331_; lean_object* v___x_336_; lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_321_ = lean_nat_add(v_lo_307_, v_hi_308_);
v___x_322_ = lean_unsigned_to_nat(1u);
v_mid_323_ = lean_nat_shiftr(v___x_321_, v___x_322_);
lean_dec(v___x_321_);
v___x_336_ = lean_array_fget_borrowed(v_as_306_, v_mid_323_);
v___x_337_ = lean_array_fget_borrowed(v_as_306_, v_lo_307_);
v___x_338_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0(v___x_336_, v___x_337_);
if (v___x_338_ == 0)
{
v___y_331_ = v_as_306_;
goto v___jp_330_;
}
else
{
lean_object* v___x_339_; 
v___x_339_ = lean_array_fswap(v_as_306_, v_lo_307_, v_mid_323_);
v___y_331_ = v___x_339_;
goto v___jp_330_;
}
v___jp_324_:
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = lean_array_fget_borrowed(v___y_325_, v_mid_323_);
v___x_327_ = lean_array_fget_borrowed(v___y_325_, v_hi_308_);
v___x_328_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0(v___x_326_, v___x_327_);
if (v___x_328_ == 0)
{
lean_dec(v_mid_323_);
v___y_310_ = v___y_325_;
goto v___jp_309_;
}
else
{
lean_object* v___x_329_; 
v___x_329_ = lean_array_fswap(v___y_325_, v_mid_323_, v_hi_308_);
lean_dec(v_mid_323_);
v___y_310_ = v___x_329_;
goto v___jp_309_;
}
}
v___jp_330_:
{
lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_332_ = lean_array_fget_borrowed(v___y_331_, v_hi_308_);
v___x_333_ = lean_array_fget_borrowed(v___y_331_, v_lo_307_);
v___x_334_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___lam__0(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
v___y_325_ = v___y_331_;
goto v___jp_324_;
}
else
{
lean_object* v___x_335_; 
v___x_335_ = lean_array_fswap(v___y_331_, v_lo_307_, v_hi_308_);
v___y_325_ = v___x_335_;
goto v___jp_324_;
}
}
}
v___jp_309_:
{
lean_object* v_pivot_311_; lean_object* v___x_312_; lean_object* v_fst_313_; lean_object* v_snd_314_; uint8_t v___x_315_; 
v_pivot_311_ = lean_array_fget(v___y_310_, v_hi_308_);
lean_inc_n(v_lo_307_, 2);
v___x_312_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg(v_hi_308_, v_pivot_311_, v___y_310_, v_lo_307_, v_lo_307_);
lean_dec(v_pivot_311_);
v_fst_313_ = lean_ctor_get(v___x_312_, 0);
lean_inc(v_fst_313_);
v_snd_314_ = lean_ctor_get(v___x_312_, 1);
lean_inc(v_snd_314_);
lean_dec_ref(v___x_312_);
v___x_315_ = lean_nat_dec_le(v_hi_308_, v_fst_313_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_316_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg(v_n_305_, v_snd_314_, v_lo_307_, v_fst_313_);
v___x_317_ = lean_unsigned_to_nat(1u);
v___x_318_ = lean_nat_add(v_fst_313_, v___x_317_);
lean_dec(v_fst_313_);
v_as_306_ = v___x_316_;
v_lo_307_ = v___x_318_;
goto _start;
}
else
{
lean_dec(v_fst_313_);
lean_dec(v_lo_307_);
return v_snd_314_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg___boxed(lean_object* v_n_340_, lean_object* v_as_341_, lean_object* v_lo_342_, lean_object* v_hi_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg(v_n_340_, v_as_341_, v_lo_342_, v_hi_343_);
lean_dec(v_hi_343_);
lean_dec(v_n_340_);
return v_res_344_;
}
}
static lean_object* _init_l_Lean_sortExprs___closed__0(void){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_345_ = lean_box(0);
v___x_346_ = lean_unsigned_to_nat(16u);
v___x_347_ = lean_mk_array(v___x_346_, v___x_345_);
return v___x_347_;
}
}
static lean_object* _init_l_Lean_sortExprs___closed__1(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_348_ = lean_obj_once(&l_Lean_sortExprs___closed__0, &l_Lean_sortExprs___closed__0_once, _init_l_Lean_sortExprs___closed__0);
v___x_349_ = lean_unsigned_to_nat(0u);
v___x_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v___x_348_);
return v___x_350_;
}
}
static lean_object* _init_l_Lean_sortExprs___closed__2(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_351_ = lean_obj_once(&l_Lean_sortExprs___closed__1, &l_Lean_sortExprs___closed__1_once, _init_l_Lean_sortExprs___closed__1);
v___x_352_ = lean_unsigned_to_nat(0u);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v___x_351_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_sortExprs(lean_object* v_es_354_, uint8_t v_lt_355_){
_start:
{
lean_object* v___y_357_; lean_object* v_snd_358_; lean_object* v___y_364_; size_t v_sz_374_; size_t v___x_375_; lean_object* v_es_376_; 
v_sz_374_ = lean_array_size(v_es_354_);
v___x_375_ = ((size_t)0ULL);
v_es_376_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(v_sz_374_, v___x_375_, v_es_354_);
if (v_lt_355_ == 0)
{
lean_object* v___x_377_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_377_ = lean_array_get_size(v_es_376_);
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = lean_nat_dec_eq(v___x_377_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___y_387_; uint8_t v___x_389_; 
v___x_384_ = lean_unsigned_to_nat(1u);
v___x_385_ = lean_nat_sub(v___x_377_, v___x_384_);
v___x_389_ = lean_nat_dec_le(v___x_382_, v___x_385_);
if (v___x_389_ == 0)
{
lean_inc(v___x_385_);
v___y_387_ = v___x_385_;
goto v___jp_386_;
}
else
{
v___y_387_ = v___x_382_;
goto v___jp_386_;
}
v___jp_386_:
{
uint8_t v___x_388_; 
v___x_388_ = lean_nat_dec_le(v___y_387_, v___x_385_);
if (v___x_388_ == 0)
{
lean_dec(v___x_385_);
lean_inc(v___y_387_);
v___y_379_ = v___y_387_;
v___y_380_ = v___y_387_;
goto v___jp_378_;
}
else
{
v___y_379_ = v___y_387_;
v___y_380_ = v___x_385_;
goto v___jp_378_;
}
}
}
else
{
v___y_364_ = v_es_376_;
goto v___jp_363_;
}
v___jp_378_:
{
lean_object* v___x_381_; 
v___x_381_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg(v___x_377_, v_es_376_, v___y_379_, v___y_380_);
lean_dec(v___y_380_);
v___y_364_ = v___x_381_;
goto v___jp_363_;
}
}
else
{
lean_object* v___x_390_; lean_object* v___y_392_; lean_object* v___y_393_; lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_390_ = lean_array_get_size(v_es_376_);
v___x_395_ = lean_unsigned_to_nat(0u);
v___x_396_ = lean_nat_dec_eq(v___x_390_, v___x_395_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___y_400_; uint8_t v___x_402_; 
v___x_397_ = lean_unsigned_to_nat(1u);
v___x_398_ = lean_nat_sub(v___x_390_, v___x_397_);
v___x_402_ = lean_nat_dec_le(v___x_395_, v___x_398_);
if (v___x_402_ == 0)
{
lean_inc(v___x_398_);
v___y_400_ = v___x_398_;
goto v___jp_399_;
}
else
{
v___y_400_ = v___x_395_;
goto v___jp_399_;
}
v___jp_399_:
{
uint8_t v___x_401_; 
v___x_401_ = lean_nat_dec_le(v___y_400_, v___x_398_);
if (v___x_401_ == 0)
{
lean_dec(v___x_398_);
lean_inc(v___y_400_);
v___y_392_ = v___y_400_;
v___y_393_ = v___y_400_;
goto v___jp_391_;
}
else
{
v___y_392_ = v___y_400_;
v___y_393_ = v___x_398_;
goto v___jp_391_;
}
}
}
else
{
v___y_364_ = v_es_376_;
goto v___jp_363_;
}
v___jp_391_:
{
lean_object* v___x_394_; 
v___x_394_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg(v___x_390_, v_es_376_, v___y_392_, v___y_393_);
lean_dec(v___y_393_);
v___y_364_ = v___x_394_;
goto v___jp_363_;
}
}
v___jp_356_:
{
size_t v_sz_359_; size_t v___x_360_; lean_object* v_es_361_; lean_object* v___x_362_; 
v_sz_359_ = lean_array_size(v___y_357_);
v___x_360_ = ((size_t)0ULL);
v_es_361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_sortExprs_spec__1(v_sz_359_, v___x_360_, v___y_357_);
v___x_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_362_, 0, v_es_361_);
lean_ctor_set(v___x_362_, 1, v_snd_358_);
return v___x_362_;
}
v___jp_363_:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_365_ = lean_unsigned_to_nat(0u);
v___x_366_ = lean_obj_once(&l_Lean_sortExprs___closed__1, &l_Lean_sortExprs___closed__1_once, _init_l_Lean_sortExprs___closed__1);
v___x_367_ = lean_array_get_size(v___y_364_);
v___x_368_ = lean_nat_dec_lt(v___x_365_, v___x_367_);
if (v___x_368_ == 0)
{
v___y_357_ = v___y_364_;
v_snd_358_ = v___x_366_;
goto v___jp_356_;
}
else
{
lean_object* v___x_369_; size_t v___x_370_; size_t v___x_371_; lean_object* v___x_372_; lean_object* v_snd_373_; 
v___x_369_ = lean_obj_once(&l_Lean_sortExprs___closed__2, &l_Lean_sortExprs___closed__2_once, _init_l_Lean_sortExprs___closed__2);
v___x_370_ = ((size_t)0ULL);
v___x_371_ = lean_usize_of_nat(v___x_367_);
v___x_372_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_sortExprs_spec__2(v___y_364_, v___x_370_, v___x_371_, v___x_369_);
v_snd_373_ = lean_ctor_get(v___x_372_, 1);
lean_inc(v_snd_373_);
lean_dec_ref(v___x_372_);
v___y_357_ = v___y_364_;
v_snd_358_ = v_snd_373_;
goto v___jp_356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_sortExprs___boxed(lean_object* v_es_403_, lean_object* v_lt_404_){
_start:
{
uint8_t v_lt_boxed_405_; lean_object* v_res_406_; 
v_lt_boxed_405_ = lean_unbox(v_lt_404_);
v_res_406_ = l_Lean_sortExprs(v_es_403_, v_lt_boxed_405_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0(lean_object* v_00_u03b2_407_, lean_object* v_m_408_, lean_object* v_a_409_, lean_object* v_b_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0___redArg(v_m_408_, v_a_409_, v_b_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3(lean_object* v_as_412_, size_t v_sz_413_, size_t v_i_414_, lean_object* v_bs_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___redArg(v_sz_413_, v_i_414_, v_bs_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3___boxed(lean_object* v_as_417_, lean_object* v_sz_418_, lean_object* v_i_419_, lean_object* v_bs_420_){
_start:
{
size_t v_sz_boxed_421_; size_t v_i_boxed_422_; lean_object* v_res_423_; 
v_sz_boxed_421_ = lean_unbox_usize(v_sz_418_);
lean_dec(v_sz_418_);
v_i_boxed_422_ = lean_unbox_usize(v_i_419_);
lean_dec(v_i_419_);
v_res_423_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_sortExprs_spec__3(v_as_417_, v_sz_boxed_421_, v_i_boxed_422_, v_bs_420_);
lean_dec_ref(v_as_417_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4(lean_object* v_n_424_, lean_object* v_as_425_, lean_object* v_lo_426_, lean_object* v_hi_427_, lean_object* v_w_428_, lean_object* v_hlo_429_, lean_object* v_hhi_430_){
_start:
{
lean_object* v___x_431_; 
v___x_431_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___redArg(v_n_424_, v_as_425_, v_lo_426_, v_hi_427_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4___boxed(lean_object* v_n_432_, lean_object* v_as_433_, lean_object* v_lo_434_, lean_object* v_hi_435_, lean_object* v_w_436_, lean_object* v_hlo_437_, lean_object* v_hhi_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4(v_n_432_, v_as_433_, v_lo_434_, v_hi_435_, v_w_436_, v_hlo_437_, v_hhi_438_);
lean_dec(v_hi_435_);
lean_dec(v_n_432_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5(lean_object* v_n_440_, lean_object* v_as_441_, lean_object* v_lo_442_, lean_object* v_hi_443_, lean_object* v_w_444_, lean_object* v_hlo_445_, lean_object* v_hhi_446_){
_start:
{
lean_object* v___x_447_; 
v___x_447_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___redArg(v_n_440_, v_as_441_, v_lo_442_, v_hi_443_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5___boxed(lean_object* v_n_448_, lean_object* v_as_449_, lean_object* v_lo_450_, lean_object* v_hi_451_, lean_object* v_w_452_, lean_object* v_hlo_453_, lean_object* v_hhi_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5(v_n_448_, v_as_449_, v_lo_450_, v_hi_451_, v_w_452_, v_hlo_453_, v_hhi_454_);
lean_dec(v_hi_451_);
lean_dec(v_n_448_);
return v_res_455_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0(lean_object* v_00_u03b2_456_, lean_object* v_a_457_, lean_object* v_x_458_){
_start:
{
uint8_t v___x_459_; 
v___x_459_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___redArg(v_a_457_, v_x_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0___boxed(lean_object* v_00_u03b2_460_, lean_object* v_a_461_, lean_object* v_x_462_){
_start:
{
uint8_t v_res_463_; lean_object* v_r_464_; 
v_res_463_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__0(v_00_u03b2_460_, v_a_461_, v_x_462_);
lean_dec(v_x_462_);
lean_dec(v_a_461_);
v_r_464_ = lean_box(v_res_463_);
return v_r_464_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1(lean_object* v_00_u03b2_465_, lean_object* v_data_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1___redArg(v_data_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2(lean_object* v_00_u03b2_468_, lean_object* v_a_469_, lean_object* v_b_470_, lean_object* v_x_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__2___redArg(v_a_469_, v_b_470_, v_x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7(lean_object* v_n_473_, lean_object* v_lo_474_, lean_object* v_hi_475_, lean_object* v_hhi_476_, lean_object* v_pivot_477_, lean_object* v_as_478_, lean_object* v_i_479_, lean_object* v_k_480_, lean_object* v_ilo_481_, lean_object* v_ik_482_, lean_object* v_w_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___redArg(v_hi_475_, v_pivot_477_, v_as_478_, v_i_479_, v_k_480_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7___boxed(lean_object* v_n_485_, lean_object* v_lo_486_, lean_object* v_hi_487_, lean_object* v_hhi_488_, lean_object* v_pivot_489_, lean_object* v_as_490_, lean_object* v_i_491_, lean_object* v_k_492_, lean_object* v_ilo_493_, lean_object* v_ik_494_, lean_object* v_w_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__4_spec__7(v_n_485_, v_lo_486_, v_hi_487_, v_hhi_488_, v_pivot_489_, v_as_490_, v_i_491_, v_k_492_, v_ilo_493_, v_ik_494_, v_w_495_);
lean_dec_ref(v_pivot_489_);
lean_dec(v_hi_487_);
lean_dec(v_lo_486_);
lean_dec(v_n_485_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9(lean_object* v_n_497_, lean_object* v_lo_498_, lean_object* v_hi_499_, lean_object* v_hhi_500_, lean_object* v_pivot_501_, lean_object* v_as_502_, lean_object* v_i_503_, lean_object* v_k_504_, lean_object* v_ilo_505_, lean_object* v_ik_506_, lean_object* v_w_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___redArg(v_hi_499_, v_pivot_501_, v_as_502_, v_i_503_, v_k_504_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9___boxed(lean_object* v_n_509_, lean_object* v_lo_510_, lean_object* v_hi_511_, lean_object* v_hhi_512_, lean_object* v_pivot_513_, lean_object* v_as_514_, lean_object* v_i_515_, lean_object* v_k_516_, lean_object* v_ilo_517_, lean_object* v_ik_518_, lean_object* v_w_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_sortExprs_spec__5_spec__9(v_n_509_, v_lo_510_, v_hi_511_, v_hhi_512_, v_pivot_513_, v_as_514_, v_i_515_, v_k_516_, v_ilo_517_, v_ik_518_, v_w_519_);
lean_dec_ref(v_pivot_513_);
lean_dec(v_hi_511_);
lean_dec(v_lo_510_);
lean_dec(v_n_509_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_521_, lean_object* v_i_522_, lean_object* v_source_523_, lean_object* v_target_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2___redArg(v_i_522_, v_source_523_, v_target_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8(lean_object* v_00_u03b2_526_, lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
lean_object* v___x_529_; 
v___x_529_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_sortExprs_spec__0_spec__1_spec__2_spec__8___redArg(v_x_527_, v_x_528_);
return v___x_529_;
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
