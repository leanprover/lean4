// Lean compiler output
// Module: Lean.Util.NumApps
// Imports: public import Lean.Expr public import Lean.Util.PtrSet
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
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_mkPtrSet___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Expr_NumApps_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Expr_NumApps_visit___closed__0 = (const lean_object*)&l_Lean_Expr_NumApps_visit___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_NumApps_visit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Expr_NumApps_main___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_NumApps_main___closed__0;
static lean_once_cell_t l_Lean_Expr_NumApps_main___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_NumApps_main___closed__1;
LEAN_EXPORT lean_object* l_Lean_Expr_NumApps_main(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_NumApps_0__Lean_Expr_numApps_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Expr_numApps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Expr_numApps___closed__0 = (const lean_object*)&l_Lean_Expr_numApps___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Expr_numApps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_numApps___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_3_; lean_object* v_value_4_; lean_object* v_tail_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_31_; 
v_key_3_ = lean_ctor_get(v_x_2_, 0);
v_value_4_ = lean_ctor_get(v_x_2_, 1);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v_isSharedCheck_31_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_31_ == 0)
{
v___x_7_ = v_x_2_;
v_isShared_8_ = v_isSharedCheck_31_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_tail_5_);
lean_inc(v_value_4_);
lean_inc(v_key_3_);
lean_dec(v_x_2_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_31_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___x_9_; size_t v___x_10_; uint64_t v___x_11_; uint64_t v___x_12_; uint64_t v___x_13_; uint64_t v___x_14_; uint64_t v___x_15_; uint64_t v_fold_16_; uint64_t v___x_17_; uint64_t v___x_18_; uint64_t v___x_19_; size_t v___x_20_; size_t v___x_21_; size_t v___x_22_; size_t v___x_23_; size_t v___x_24_; lean_object* v___x_25_; lean_object* v___x_27_; 
v___x_9_ = lean_array_get_size(v_x_1_);
v___x_10_ = lean_ptr_addr(v_key_3_);
v___x_11_ = lean_usize_to_uint64(v___x_10_);
v___x_12_ = 11ULL;
v___x_13_ = lean_uint64_mix_hash(v___x_11_, v___x_12_);
v___x_14_ = 32ULL;
v___x_15_ = lean_uint64_shift_right(v___x_13_, v___x_14_);
v_fold_16_ = lean_uint64_xor(v___x_13_, v___x_15_);
v___x_17_ = 16ULL;
v___x_18_ = lean_uint64_shift_right(v_fold_16_, v___x_17_);
v___x_19_ = lean_uint64_xor(v_fold_16_, v___x_18_);
v___x_20_ = lean_uint64_to_usize(v___x_19_);
v___x_21_ = lean_usize_of_nat(v___x_9_);
v___x_22_ = ((size_t)1ULL);
v___x_23_ = lean_usize_sub(v___x_21_, v___x_22_);
v___x_24_ = lean_usize_land(v___x_20_, v___x_23_);
v___x_25_ = lean_array_uget_borrowed(v_x_1_, v___x_24_);
lean_inc(v___x_25_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 2, v___x_25_);
v___x_27_ = v___x_7_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_30_; 
v_reuseFailAlloc_30_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_30_, 0, v_key_3_);
lean_ctor_set(v_reuseFailAlloc_30_, 1, v_value_4_);
lean_ctor_set(v_reuseFailAlloc_30_, 2, v___x_25_);
v___x_27_ = v_reuseFailAlloc_30_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
lean_object* v___x_28_; 
v___x_28_ = lean_array_uset(v_x_1_, v___x_24_, v___x_27_);
v_x_1_ = v___x_28_;
v_x_2_ = v_tail_5_;
goto _start;
}
}
}
else
{
return v_x_1_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4___redArg(lean_object* v_i_32_, lean_object* v_source_33_, lean_object* v_target_34_){
_start:
{
lean_object* v___x_35_; uint8_t v___x_36_; 
v___x_35_ = lean_array_get_size(v_source_33_);
v___x_36_ = lean_nat_dec_lt(v_i_32_, v___x_35_);
if (v___x_36_ == 0)
{
lean_dec_ref(v_source_33_);
lean_dec(v_i_32_);
return v_target_34_;
}
else
{
lean_object* v_xs_37_; lean_object* v_es_38_; lean_object* v___x_39_; lean_object* v_source_40_; lean_object* v_target_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v_xs_37_ = lean_ensure_exclusive_array(v_source_33_);
v_es_38_ = lean_array_fget_borrowed(v_xs_37_, v_i_32_);
v___x_39_ = lean_box(0);
v_source_40_ = lean_array_fset_exclusive_no_dec(v_xs_37_, v_i_32_, v___x_39_);
v_target_41_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5___redArg(v_target_34_, v_es_38_);
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_nat_add(v_i_32_, v___x_42_);
lean_dec(v_i_32_);
v_i_32_ = v___x_43_;
v_source_33_ = v_source_40_;
v_target_34_ = v_target_41_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(lean_object* v_data_45_){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v_nbuckets_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_46_ = lean_array_get_size(v_data_45_);
v___x_47_ = lean_unsigned_to_nat(2u);
v_nbuckets_48_ = lean_nat_mul(v___x_46_, v___x_47_);
v___x_49_ = lean_unsigned_to_nat(0u);
v___x_50_ = lean_box(0);
v___x_51_ = lean_mk_array(v_nbuckets_48_, v___x_50_);
v___x_52_ = lean_array_propagate_mark(v_data_45_, v___x_51_);
v___x_53_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4___redArg(v___x_49_, v_data_45_, v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(lean_object* v_a_54_, lean_object* v_x_55_){
_start:
{
if (!lean_is_scalar(v_x_55_))
{
lean_object* v_key_57_; lean_object* v_tail_58_; size_t v___x_59_; size_t v___x_60_; uint8_t v___x_61_; 
v_key_57_ = lean_ctor_get(v_x_55_, 0);
v_tail_58_ = lean_ctor_get(v_x_55_, 2);
v___x_59_ = lean_ptr_addr(v_key_57_);
v___x_60_ = lean_ptr_addr(v_a_54_);
v___x_61_ = lean_usize_dec_eq(v___x_59_, v___x_60_);
if (v___x_61_ == 0)
{
v_x_55_ = v_tail_58_;
goto _start;
}
else
{
return v___x_61_;
}
}
else
{
uint8_t v___x_56_; 
v___x_56_ = 0;
return v___x_56_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg___boxed(lean_object* v_a_63_, lean_object* v_x_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_63_, v_x_64_);
lean_dec(v_x_64_);
lean_dec_ref(v_a_63_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(lean_object* v_m_67_, lean_object* v_a_68_, lean_object* v_b_69_){
_start:
{
lean_object* v_size_70_; lean_object* v_buckets_71_; lean_object* v___x_72_; size_t v___x_73_; uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v___x_78_; uint64_t v_fold_79_; uint64_t v___x_80_; uint64_t v___x_81_; uint64_t v___x_82_; size_t v___x_83_; size_t v___x_84_; size_t v___x_85_; size_t v___x_86_; size_t v___x_87_; lean_object* v_bkt_88_; uint8_t v___x_89_; 
v_size_70_ = lean_ctor_get(v_m_67_, 0);
v_buckets_71_ = lean_ctor_get(v_m_67_, 1);
v___x_72_ = lean_array_get_size(v_buckets_71_);
v___x_73_ = lean_ptr_addr(v_a_68_);
v___x_74_ = lean_usize_to_uint64(v___x_73_);
v___x_75_ = 11ULL;
v___x_76_ = lean_uint64_mix_hash(v___x_74_, v___x_75_);
v___x_77_ = 32ULL;
v___x_78_ = lean_uint64_shift_right(v___x_76_, v___x_77_);
v_fold_79_ = lean_uint64_xor(v___x_76_, v___x_78_);
v___x_80_ = 16ULL;
v___x_81_ = lean_uint64_shift_right(v_fold_79_, v___x_80_);
v___x_82_ = lean_uint64_xor(v_fold_79_, v___x_81_);
v___x_83_ = lean_uint64_to_usize(v___x_82_);
v___x_84_ = lean_usize_of_nat(v___x_72_);
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_sub(v___x_84_, v___x_85_);
v___x_87_ = lean_usize_land(v___x_83_, v___x_86_);
v_bkt_88_ = lean_array_uget_borrowed(v_buckets_71_, v___x_87_);
v___x_89_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_68_, v_bkt_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_110_; 
lean_inc_ref(v_buckets_71_);
lean_inc(v_size_70_);
v_isSharedCheck_110_ = !lean_is_exclusive(v_m_67_);
if (v_isSharedCheck_110_ == 0)
{
lean_object* v_unused_111_; lean_object* v_unused_112_; 
v_unused_111_ = lean_ctor_get(v_m_67_, 1);
lean_dec(v_unused_111_);
v_unused_112_ = lean_ctor_get(v_m_67_, 0);
lean_dec(v_unused_112_);
v___x_91_ = v_m_67_;
v_isShared_92_ = v_isSharedCheck_110_;
goto v_resetjp_90_;
}
else
{
lean_dec(v_m_67_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_110_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_93_; lean_object* v_size_x27_94_; lean_object* v___x_95_; lean_object* v_buckets_x27_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_93_ = lean_unsigned_to_nat(1u);
v_size_x27_94_ = lean_nat_add(v_size_70_, v___x_93_);
lean_dec(v_size_70_);
lean_inc(v_bkt_88_);
v___x_95_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_95_, 0, v_a_68_);
lean_ctor_set(v___x_95_, 1, v_b_69_);
lean_ctor_set(v___x_95_, 2, v_bkt_88_);
v_buckets_x27_96_ = lean_array_uset(v_buckets_71_, v___x_87_, v___x_95_);
v___x_97_ = lean_unsigned_to_nat(4u);
v___x_98_ = lean_nat_mul(v_size_x27_94_, v___x_97_);
v___x_99_ = lean_unsigned_to_nat(3u);
v___x_100_ = lean_nat_div(v___x_98_, v___x_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_array_get_size(v_buckets_x27_96_);
v___x_102_ = lean_nat_dec_le(v___x_100_, v___x_101_);
lean_dec(v___x_100_);
if (v___x_102_ == 0)
{
lean_object* v_val_103_; lean_object* v___x_105_; 
v_val_103_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(v_buckets_x27_96_);
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 1, v_val_103_);
lean_ctor_set(v___x_91_, 0, v_size_x27_94_);
v___x_105_ = v___x_91_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_size_x27_94_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_val_103_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
else
{
lean_object* v___x_108_; 
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 1, v_buckets_x27_96_);
lean_ctor_set(v___x_91_, 0, v_size_x27_94_);
v___x_108_ = v___x_91_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_size_x27_94_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_buckets_x27_96_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
return v___x_108_;
}
}
}
}
else
{
lean_dec(v_b_69_);
lean_dec_ref(v_a_68_);
return v_m_67_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(lean_object* v_m_113_, lean_object* v_a_114_){
_start:
{
lean_object* v_buckets_115_; lean_object* v___x_116_; size_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v_fold_123_; uint64_t v___x_124_; uint64_t v___x_125_; uint64_t v___x_126_; size_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; lean_object* v___x_132_; uint8_t v___x_133_; 
v_buckets_115_ = lean_ctor_get(v_m_113_, 1);
v___x_116_ = lean_array_get_size(v_buckets_115_);
v___x_117_ = lean_ptr_addr(v_a_114_);
v___x_118_ = lean_usize_to_uint64(v___x_117_);
v___x_119_ = 11ULL;
v___x_120_ = lean_uint64_mix_hash(v___x_118_, v___x_119_);
v___x_121_ = 32ULL;
v___x_122_ = lean_uint64_shift_right(v___x_120_, v___x_121_);
v_fold_123_ = lean_uint64_xor(v___x_120_, v___x_122_);
v___x_124_ = 16ULL;
v___x_125_ = lean_uint64_shift_right(v_fold_123_, v___x_124_);
v___x_126_ = lean_uint64_xor(v_fold_123_, v___x_125_);
v___x_127_ = lean_uint64_to_usize(v___x_126_);
v___x_128_ = lean_usize_of_nat(v___x_116_);
v___x_129_ = ((size_t)1ULL);
v___x_130_ = lean_usize_sub(v___x_128_, v___x_129_);
v___x_131_ = lean_usize_land(v___x_127_, v___x_130_);
v___x_132_ = lean_array_uget_borrowed(v_buckets_115_, v___x_131_);
v___x_133_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_114_, v___x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg___boxed(lean_object* v_m_134_, lean_object* v_a_135_){
_start:
{
uint8_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(v_m_134_, v_a_135_);
lean_dec_ref(v_a_135_);
lean_dec_ref(v_m_134_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_NumApps_visit(lean_object* v_e_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_d_143_; lean_object* v_b_144_; lean_object* v___y_145_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___y_171_; lean_object* v_visited_172_; lean_object* v_counters_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v_f_182_; lean_object* v_args_183_; lean_object* v___y_184_; lean_object* v_visited_191_; lean_object* v_counters_192_; uint8_t v___x_193_; 
v_visited_191_ = lean_ctor_get(v_a_141_, 0);
v_counters_192_ = lean_ctor_get(v_a_141_, 1);
v___x_193_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(v_visited_191_, v_e_140_);
if (v___x_193_ == 0)
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_224_; 
lean_inc(v_counters_192_);
lean_inc_ref(v_visited_191_);
v_isSharedCheck_224_ = !lean_is_exclusive(v_a_141_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; lean_object* v_unused_226_; 
v_unused_225_ = lean_ctor_get(v_a_141_, 1);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_a_141_, 0);
lean_dec(v_unused_226_);
v___x_195_ = v_a_141_;
v_isShared_196_ = v_isSharedCheck_224_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_a_141_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_224_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_200_; 
v___x_197_ = lean_box(0);
lean_inc_ref(v_e_140_);
v___x_198_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(v_visited_191_, v_e_140_, v___x_197_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_198_);
v___x_200_ = v___x_195_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_counters_192_);
v___x_200_ = v_reuseFailAlloc_223_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
switch(lean_ptr_tag(v_e_140_))
{
case 7:
{
lean_object* v_binderType_201_; lean_object* v_body_202_; 
v_binderType_201_ = lean_ctor_get(v_e_140_, 1);
lean_inc_ref(v_binderType_201_);
v_body_202_ = lean_ctor_get(v_e_140_, 2);
lean_inc_ref(v_body_202_);
lean_dec_ref_known(v_e_140_, 3);
v_d_143_ = v_binderType_201_;
v_b_144_ = v_body_202_;
v___y_145_ = v___x_200_;
goto v___jp_142_;
}
case 6:
{
lean_object* v_binderType_203_; lean_object* v_body_204_; 
v_binderType_203_ = lean_ctor_get(v_e_140_, 1);
lean_inc_ref(v_binderType_203_);
v_body_204_ = lean_ctor_get(v_e_140_, 2);
lean_inc_ref(v_body_204_);
lean_dec_ref_known(v_e_140_, 3);
v_d_143_ = v_binderType_203_;
v_b_144_ = v_body_204_;
v___y_145_ = v___x_200_;
goto v___jp_142_;
}
case 10:
{
lean_object* v_expr_205_; 
v_expr_205_ = lean_ctor_get(v_e_140_, 1);
lean_inc_ref(v_expr_205_);
lean_dec_ref_known(v_e_140_, 2);
v_e_140_ = v_expr_205_;
v_a_141_ = v___x_200_;
goto _start;
}
case 8:
{
lean_object* v_type_207_; lean_object* v_value_208_; lean_object* v_body_209_; lean_object* v___x_210_; lean_object* v_snd_211_; lean_object* v___x_212_; lean_object* v_snd_213_; 
v_type_207_ = lean_ctor_get(v_e_140_, 1);
lean_inc_ref(v_type_207_);
v_value_208_ = lean_ctor_get(v_e_140_, 2);
lean_inc_ref(v_value_208_);
v_body_209_ = lean_ctor_get(v_e_140_, 3);
lean_inc_ref(v_body_209_);
lean_dec_ref_known(v_e_140_, 4);
v___x_210_ = l_Lean_Expr_NumApps_visit(v_type_207_, v___x_200_);
v_snd_211_ = lean_ctor_get(v___x_210_, 1);
lean_inc(v_snd_211_);
lean_dec_ref(v___x_210_);
v___x_212_ = l_Lean_Expr_NumApps_visit(v_value_208_, v_snd_211_);
v_snd_213_ = lean_ctor_get(v___x_212_, 1);
lean_inc(v_snd_213_);
lean_dec_ref(v___x_212_);
v_e_140_ = v_body_209_;
v_a_141_ = v_snd_213_;
goto _start;
}
case 5:
{
lean_object* v___x_215_; uint8_t v___x_216_; 
v___x_215_ = l_Lean_Expr_getAppFn(v_e_140_);
v___x_216_ = l_Lean_Expr_isApp(v_e_140_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; 
lean_dec_ref_known(v_e_140_, 2);
v___x_217_ = ((lean_object*)(l_Lean_Expr_NumApps_visit___closed__0));
v_f_182_ = v___x_215_;
v_args_183_ = v___x_217_;
v___y_184_ = v___x_200_;
goto v___jp_181_;
}
else
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = l_Lean_Expr_getAppNumArgs(v_e_140_);
v___x_219_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_218_, v_e_140_);
lean_dec_ref_known(v_e_140_, 2);
lean_dec(v___x_218_);
v_f_182_ = v___x_215_;
v_args_183_ = v___x_219_;
v___y_184_ = v___x_200_;
goto v___jp_181_;
}
}
case 11:
{
lean_object* v_struct_220_; 
v_struct_220_ = lean_ctor_get(v_e_140_, 2);
lean_inc_ref(v_struct_220_);
lean_dec_ref_known(v_e_140_, 3);
v_e_140_ = v_struct_220_;
v_a_141_ = v___x_200_;
goto _start;
}
default: 
{
lean_object* v___x_222_; 
lean_dec_ref(v_e_140_);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_197_);
lean_ctor_set(v___x_222_, 1, v___x_200_);
return v___x_222_;
}
}
}
}
}
else
{
lean_object* v___x_227_; lean_object* v___x_228_; 
lean_dec_ref(v_e_140_);
v___x_227_ = lean_box(0);
v___x_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
lean_ctor_set(v___x_228_, 1, v_a_141_);
return v___x_228_;
}
v___jp_142_:
{
lean_object* v___x_146_; lean_object* v_snd_147_; 
v___x_146_ = l_Lean_Expr_NumApps_visit(v_d_143_, v___y_145_);
v_snd_147_ = lean_ctor_get(v___x_146_, 1);
lean_inc(v_snd_147_);
lean_dec_ref(v___x_146_);
v_e_140_ = v_b_144_;
v_a_141_ = v_snd_147_;
goto _start;
}
v___jp_149_:
{
lean_object* v___x_153_; lean_object* v_snd_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_168_; 
v___x_153_ = l_Lean_Expr_NumApps_visit(v___y_150_, v___y_152_);
v_snd_154_ = lean_ctor_get(v___x_153_, 1);
v_isSharedCheck_168_ = !lean_is_exclusive(v___x_153_);
if (v_isSharedCheck_168_ == 0)
{
lean_object* v_unused_169_; 
v_unused_169_ = lean_ctor_get(v___x_153_, 0);
lean_dec(v_unused_169_);
v___x_156_ = v___x_153_;
v_isShared_157_ = v_isSharedCheck_168_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_snd_154_);
lean_dec(v___x_153_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_168_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_158_ = lean_unsigned_to_nat(0u);
v___x_159_ = lean_array_get_size(v___y_151_);
v___x_160_ = lean_box(0);
v___x_161_ = lean_nat_dec_lt(v___x_158_, v___x_159_);
if (v___x_161_ == 0)
{
lean_object* v___x_163_; 
lean_dec_ref(v___y_151_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 0, v___x_160_);
v___x_163_ = v___x_156_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v_snd_154_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
else
{
size_t v___x_165_; size_t v___x_166_; lean_object* v___x_167_; 
lean_del_object(v___x_156_);
v___x_165_ = ((size_t)0ULL);
v___x_166_ = lean_usize_of_nat(v___x_159_);
v___x_167_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(v___y_151_, v___x_165_, v___x_166_, v___x_160_, v_snd_154_);
lean_dec_ref(v___y_151_);
return v___x_167_;
}
}
}
v___jp_170_:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_177_ = lean_unsigned_to_nat(1u);
v___x_178_ = lean_nat_add(v___y_176_, v___x_177_);
lean_dec(v___y_176_);
v___x_179_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___y_174_, v___x_178_, v_counters_173_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v_visited_172_);
lean_ctor_set(v___x_180_, 1, v___x_179_);
v___y_150_ = v___y_171_;
v___y_151_ = v___y_175_;
v___y_152_ = v___x_180_;
goto v___jp_149_;
}
v___jp_181_:
{
if (lean_ptr_tag(v_f_182_) == 4)
{
lean_object* v_declName_185_; lean_object* v_visited_186_; lean_object* v_counters_187_; lean_object* v___x_188_; 
v_declName_185_ = lean_ctor_get(v_f_182_, 0);
lean_inc(v_declName_185_);
v_visited_186_ = lean_ctor_get(v___y_184_, 0);
lean_inc_ref(v_visited_186_);
v_counters_187_ = lean_ctor_get(v___y_184_, 1);
lean_inc(v_counters_187_);
lean_dec_ref(v___y_184_);
v___x_188_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_counters_187_, v_declName_185_);
if (!lean_is_scalar(v___x_188_))
{
lean_object* v_val_190_; 
v_val_190_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_val_190_);
lean_dec_ref_known(v___x_188_, 1);
v___y_171_ = v_f_182_;
v_visited_172_ = v_visited_186_;
v_counters_173_ = v_counters_187_;
v___y_174_ = v_declName_185_;
v___y_175_ = v_args_183_;
v___y_176_ = v_val_190_;
goto v___jp_170_;
}
else
{
lean_object* v___x_189_; 
v___x_189_ = lean_unsigned_to_nat(0u);
v___y_171_ = v_f_182_;
v_visited_172_ = v_visited_186_;
v_counters_173_ = v_counters_187_;
v___y_174_ = v_declName_185_;
v___y_175_ = v_args_183_;
v___y_176_ = v___x_189_;
goto v___jp_170_;
}
}
else
{
v___y_150_ = v_f_182_;
v___y_151_ = v_args_183_;
v___y_152_ = v___y_184_;
goto v___jp_149_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(lean_object* v_as_229_, size_t v_i_230_, size_t v_stop_231_, lean_object* v_b_232_, lean_object* v___y_233_){
_start:
{
uint8_t v___x_234_; 
v___x_234_ = lean_usize_dec_eq(v_i_230_, v_stop_231_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v_fst_237_; lean_object* v_snd_238_; size_t v___x_239_; size_t v___x_240_; 
v___x_235_ = lean_array_uget_borrowed(v_as_229_, v_i_230_);
lean_inc(v___x_235_);
v___x_236_ = l_Lean_Expr_NumApps_visit(v___x_235_, v___y_233_);
v_fst_237_ = lean_ctor_get(v___x_236_, 0);
lean_inc(v_fst_237_);
v_snd_238_ = lean_ctor_get(v___x_236_, 1);
lean_inc(v_snd_238_);
lean_dec_ref(v___x_236_);
v___x_239_ = ((size_t)1ULL);
v___x_240_ = lean_usize_add(v_i_230_, v___x_239_);
v_i_230_ = v___x_240_;
v_b_232_ = v_fst_237_;
v___y_233_ = v_snd_238_;
goto _start;
}
else
{
lean_object* v___x_242_; 
v___x_242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_242_, 0, v_b_232_);
lean_ctor_set(v___x_242_, 1, v___y_233_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0___boxed(lean_object* v_as_243_, lean_object* v_i_244_, lean_object* v_stop_245_, lean_object* v_b_246_, lean_object* v___y_247_){
_start:
{
size_t v_i_boxed_248_; size_t v_stop_boxed_249_; lean_object* v_res_250_; 
v_i_boxed_248_ = lean_unbox_usize(v_i_244_);
lean_dec(v_i_244_);
v_stop_boxed_249_ = lean_unbox_usize(v_stop_245_);
lean_dec(v_stop_245_);
v_res_250_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(v_as_243_, v_i_boxed_248_, v_stop_boxed_249_, v_b_246_, v___y_247_);
lean_dec_ref(v_as_243_);
return v_res_250_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1(lean_object* v_00_u03b2_251_, lean_object* v_m_252_, lean_object* v_a_253_){
_start:
{
uint8_t v___x_254_; 
v___x_254_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(v_m_252_, v_a_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___boxed(lean_object* v_00_u03b2_255_, lean_object* v_m_256_, lean_object* v_a_257_){
_start:
{
uint8_t v_res_258_; lean_object* v_r_259_; 
v_res_258_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1(v_00_u03b2_255_, v_m_256_, v_a_257_);
lean_dec_ref(v_a_257_);
lean_dec_ref(v_m_256_);
v_r_259_ = lean_box(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2(lean_object* v_00_u03b2_260_, lean_object* v_m_261_, lean_object* v_a_262_, lean_object* v_b_263_){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(v_m_261_, v_a_262_, v_b_263_);
return v___x_264_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1(lean_object* v_00_u03b2_265_, lean_object* v_a_266_, lean_object* v_x_267_){
_start:
{
uint8_t v___x_268_; 
v___x_268_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_266_, v_x_267_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___boxed(lean_object* v_00_u03b2_269_, lean_object* v_a_270_, lean_object* v_x_271_){
_start:
{
uint8_t v_res_272_; lean_object* v_r_273_; 
v_res_272_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1(v_00_u03b2_269_, v_a_270_, v_x_271_);
lean_dec(v_x_271_);
lean_dec_ref(v_a_270_);
v_r_273_ = lean_box(v_res_272_);
return v_r_273_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3(lean_object* v_00_u03b2_274_, lean_object* v_data_275_){
_start:
{
lean_object* v___x_276_; 
v___x_276_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(v_data_275_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_277_, lean_object* v_i_278_, lean_object* v_source_279_, lean_object* v_target_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4___redArg(v_i_278_, v_source_279_, v_target_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_282_, lean_object* v_x_283_, lean_object* v_x_284_){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5___redArg(v_x_283_, v_x_284_);
return v___x_285_;
}
}
static lean_object* _init_l_Lean_Expr_NumApps_main___closed__0(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = lean_unsigned_to_nat(64u);
v___x_287_ = l_Lean_mkPtrSet___redArg(v___x_286_);
return v___x_287_;
}
}
static lean_object* _init_l_Lean_Expr_NumApps_main___closed__1(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = lean_box(1);
v___x_289_ = lean_obj_once(&l_Lean_Expr_NumApps_main___closed__0, &l_Lean_Expr_NumApps_main___closed__0_once, _init_l_Lean_Expr_NumApps_main___closed__0);
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v___x_288_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_NumApps_main(lean_object* v_e_291_){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v_snd_294_; lean_object* v_counters_295_; 
v___x_292_ = lean_obj_once(&l_Lean_Expr_NumApps_main___closed__1, &l_Lean_Expr_NumApps_main___closed__1_once, _init_l_Lean_Expr_NumApps_main___closed__1);
v___x_293_ = l_Lean_Expr_NumApps_visit(v_e_291_, v___x_292_);
v_snd_294_ = lean_ctor_get(v___x_293_, 1);
lean_inc(v_snd_294_);
lean_dec_ref(v___x_293_);
v_counters_295_ = lean_ctor_get(v_snd_294_, 1);
lean_inc(v_counters_295_);
lean_dec(v_snd_294_);
return v_counters_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_NumApps_0__Lean_Expr_numApps_unsafe__1(lean_object* v_e_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = l_Lean_Expr_NumApps_main(v_e_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(lean_object* v_threshold_298_, lean_object* v_init_299_, lean_object* v_x_300_){
_start:
{
if (!lean_is_scalar(v_x_300_))
{
lean_object* v_k_302_; lean_object* v_v_303_; lean_object* v_l_304_; lean_object* v_r_305_; lean_object* v___x_306_; lean_object* v_a_307_; lean_object* v_a_308_; uint8_t v___x_309_; 
v_k_302_ = lean_ctor_get(v_x_300_, 1);
v_v_303_ = lean_ctor_get(v_x_300_, 2);
v_l_304_ = lean_ctor_get(v_x_300_, 3);
v_r_305_ = lean_ctor_get(v_x_300_, 4);
v___x_306_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(v_threshold_298_, v_init_299_, v_l_304_);
v_a_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_a_307_);
lean_dec_ref(v___x_306_);
v_a_308_ = lean_ctor_get(v_a_307_, 0);
lean_inc(v_a_308_);
lean_dec(v_a_307_);
v___x_309_ = lean_nat_dec_lt(v_threshold_298_, v_v_303_);
if (v___x_309_ == 0)
{
v_init_299_ = v_a_308_;
v_x_300_ = v_r_305_;
goto _start;
}
else
{
lean_object* v___x_311_; lean_object* v___x_312_; 
lean_inc(v_v_303_);
lean_inc(v_k_302_);
v___x_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_311_, 0, v_k_302_);
lean_ctor_set(v___x_311_, 1, v_v_303_);
v___x_312_ = lean_array_push(v_a_308_, v___x_311_);
v_init_299_ = v___x_312_;
v_x_300_ = v_r_305_;
goto _start;
}
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_314_, 0, v_init_299_);
v___x_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1___boxed(lean_object* v_threshold_316_, lean_object* v_init_317_, lean_object* v_x_318_, lean_object* v___y_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(v_threshold_316_, v_init_317_, v_x_318_);
lean_dec(v_x_318_);
lean_dec(v_threshold_316_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(lean_object* v_hi_321_, lean_object* v_pivot_322_, lean_object* v_as_323_, lean_object* v_i_324_, lean_object* v_k_325_){
_start:
{
uint8_t v___x_326_; 
v___x_326_ = lean_nat_dec_lt(v_k_325_, v_hi_321_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; 
lean_dec(v_k_325_);
v___x_327_ = lean_array_fswap(v_as_323_, v_i_324_, v_hi_321_);
v___x_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_328_, 0, v_i_324_);
lean_ctor_set(v___x_328_, 1, v___x_327_);
return v___x_328_;
}
else
{
lean_object* v_snd_329_; lean_object* v___x_330_; lean_object* v_snd_331_; uint8_t v___x_332_; 
v_snd_329_ = lean_ctor_get(v_pivot_322_, 1);
v___x_330_ = lean_array_fget_borrowed(v_as_323_, v_k_325_);
v_snd_331_ = lean_ctor_get(v___x_330_, 1);
v___x_332_ = lean_nat_dec_lt(v_snd_329_, v_snd_331_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_unsigned_to_nat(1u);
v___x_334_ = lean_nat_add(v_k_325_, v___x_333_);
lean_dec(v_k_325_);
v_k_325_ = v___x_334_;
goto _start;
}
else
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_336_ = lean_array_fswap(v_as_323_, v_i_324_, v_k_325_);
v___x_337_ = lean_unsigned_to_nat(1u);
v___x_338_ = lean_nat_add(v_i_324_, v___x_337_);
lean_dec(v_i_324_);
v___x_339_ = lean_nat_add(v_k_325_, v___x_337_);
lean_dec(v_k_325_);
v_as_323_ = v___x_336_;
v_i_324_ = v___x_338_;
v_k_325_ = v___x_339_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg___boxed(lean_object* v_hi_341_, lean_object* v_pivot_342_, lean_object* v_as_343_, lean_object* v_i_344_, lean_object* v_k_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(v_hi_341_, v_pivot_342_, v_as_343_, v_i_344_, v_k_345_);
lean_dec_ref(v_pivot_342_);
lean_dec(v_hi_341_);
return v_res_346_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(lean_object* v_a_347_, lean_object* v_b_348_){
_start:
{
lean_object* v_snd_349_; lean_object* v_snd_350_; uint8_t v___x_351_; 
v_snd_349_ = lean_ctor_get(v_b_348_, 1);
v_snd_350_ = lean_ctor_get(v_a_347_, 1);
v___x_351_ = lean_nat_dec_lt(v_snd_349_, v_snd_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0___boxed(lean_object* v_a_352_, lean_object* v_b_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v_a_352_, v_b_353_);
lean_dec_ref(v_b_353_);
lean_dec_ref(v_a_352_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(lean_object* v_n_356_, lean_object* v_as_357_, lean_object* v_lo_358_, lean_object* v_hi_359_){
_start:
{
lean_object* v___y_361_; uint8_t v___x_371_; 
v___x_371_ = lean_nat_dec_lt(v_lo_358_, v_hi_359_);
if (v___x_371_ == 0)
{
lean_dec(v_lo_358_);
return v_as_357_;
}
else
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v_mid_374_; lean_object* v___y_376_; lean_object* v___y_382_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_372_ = lean_nat_add(v_lo_358_, v_hi_359_);
v___x_373_ = lean_unsigned_to_nat(1u);
v_mid_374_ = lean_nat_shiftr(v___x_372_, v___x_373_);
lean_dec(v___x_372_);
v___x_387_ = lean_array_fget_borrowed(v_as_357_, v_mid_374_);
v___x_388_ = lean_array_fget_borrowed(v_as_357_, v_lo_358_);
v___x_389_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v___x_387_, v___x_388_);
if (v___x_389_ == 0)
{
v___y_382_ = v_as_357_;
goto v___jp_381_;
}
else
{
lean_object* v___x_390_; 
v___x_390_ = lean_array_fswap(v_as_357_, v_lo_358_, v_mid_374_);
v___y_382_ = v___x_390_;
goto v___jp_381_;
}
v___jp_375_:
{
lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_377_ = lean_array_fget_borrowed(v___y_376_, v_mid_374_);
v___x_378_ = lean_array_fget_borrowed(v___y_376_, v_hi_359_);
v___x_379_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v___x_377_, v___x_378_);
if (v___x_379_ == 0)
{
lean_dec(v_mid_374_);
v___y_361_ = v___y_376_;
goto v___jp_360_;
}
else
{
lean_object* v___x_380_; 
v___x_380_ = lean_array_fswap(v___y_376_, v_mid_374_, v_hi_359_);
lean_dec(v_mid_374_);
v___y_361_ = v___x_380_;
goto v___jp_360_;
}
}
v___jp_381_:
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_383_ = lean_array_fget_borrowed(v___y_382_, v_hi_359_);
v___x_384_ = lean_array_fget_borrowed(v___y_382_, v_lo_358_);
v___x_385_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v___x_383_, v___x_384_);
if (v___x_385_ == 0)
{
v___y_376_ = v___y_382_;
goto v___jp_375_;
}
else
{
lean_object* v___x_386_; 
v___x_386_ = lean_array_fswap(v___y_382_, v_lo_358_, v_hi_359_);
v___y_376_ = v___x_386_;
goto v___jp_375_;
}
}
}
v___jp_360_:
{
lean_object* v_pivot_362_; lean_object* v___x_363_; lean_object* v_fst_364_; lean_object* v_snd_365_; uint8_t v___x_366_; 
v_pivot_362_ = lean_array_fget(v___y_361_, v_hi_359_);
lean_inc_n(v_lo_358_, 2);
v___x_363_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(v_hi_359_, v_pivot_362_, v___y_361_, v_lo_358_, v_lo_358_);
lean_dec(v_pivot_362_);
v_fst_364_ = lean_ctor_get(v___x_363_, 0);
lean_inc(v_fst_364_);
v_snd_365_ = lean_ctor_get(v___x_363_, 1);
lean_inc(v_snd_365_);
lean_dec_ref(v___x_363_);
v___x_366_ = lean_nat_dec_le(v_hi_359_, v_fst_364_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_367_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v_n_356_, v_snd_365_, v_lo_358_, v_fst_364_);
v___x_368_ = lean_unsigned_to_nat(1u);
v___x_369_ = lean_nat_add(v_fst_364_, v___x_368_);
lean_dec(v_fst_364_);
v_as_357_ = v___x_367_;
v_lo_358_ = v___x_369_;
goto _start;
}
else
{
lean_dec(v_fst_364_);
lean_dec(v_lo_358_);
return v_snd_365_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___boxed(lean_object* v_n_391_, lean_object* v_as_392_, lean_object* v_lo_393_, lean_object* v_hi_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v_n_391_, v_as_392_, v_lo_393_, v_hi_394_);
lean_dec(v_hi_394_);
lean_dec(v_n_391_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_numApps(lean_object* v_e_398_, lean_object* v_threshold_399_){
_start:
{
lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_409_; lean_object* v___y_410_; lean_object* v___y_411_; lean_object* v___y_412_; lean_object* v___y_415_; lean_object* v_a_416_; lean_object* v_counters_423_; lean_object* v_result_424_; lean_object* v___x_425_; lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_434_; 
v_counters_423_ = l_Lean_Expr_NumApps_main(v_e_398_);
v_result_424_ = ((lean_object*)(l_Lean_Expr_numApps___closed__0));
v___x_425_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(v_threshold_399_, v_result_424_, v_counters_423_);
lean_dec(v_counters_423_);
v_a_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_434_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_434_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_434_;
goto v_resetjp_427_;
}
v___jp_401_:
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v___y_402_, v___y_404_, v___y_403_, v___y_405_);
lean_dec(v___y_405_);
lean_dec(v___y_402_);
v___x_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
return v___x_407_;
}
v___jp_408_:
{
uint8_t v___x_413_; 
v___x_413_ = lean_nat_dec_le(v___y_412_, v___y_411_);
if (v___x_413_ == 0)
{
lean_dec(v___y_411_);
lean_inc(v___y_412_);
v___y_402_ = v___y_409_;
v___y_403_ = v___y_412_;
v___y_404_ = v___y_410_;
v___y_405_ = v___y_412_;
goto v___jp_401_;
}
else
{
v___y_402_ = v___y_409_;
v___y_403_ = v___y_412_;
v___y_404_ = v___y_410_;
v___y_405_ = v___y_411_;
goto v___jp_401_;
}
}
v___jp_414_:
{
lean_object* v___x_417_; lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_417_ = lean_array_get_size(v_a_416_);
v___x_418_ = lean_unsigned_to_nat(0u);
v___x_419_ = lean_nat_dec_eq(v___x_417_, v___x_418_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v___x_422_; 
lean_dec_ref(v___y_415_);
v___x_420_ = lean_unsigned_to_nat(1u);
v___x_421_ = lean_nat_sub(v___x_417_, v___x_420_);
v___x_422_ = lean_nat_dec_le(v___x_418_, v___x_421_);
if (v___x_422_ == 0)
{
lean_inc(v___x_421_);
v___y_409_ = v___x_417_;
v___y_410_ = v_a_416_;
v___y_411_ = v___x_421_;
v___y_412_ = v___x_421_;
goto v___jp_408_;
}
else
{
v___y_409_ = v___x_417_;
v___y_410_ = v_a_416_;
v___y_411_ = v___x_421_;
v___y_412_ = v___x_418_;
goto v___jp_408_;
}
}
else
{
lean_dec_ref(v_a_416_);
return v___y_415_;
}
}
v_resetjp_427_:
{
lean_object* v_a_430_; lean_object* v___x_432_; 
v_a_430_ = lean_ctor_get(v_a_426_, 0);
lean_inc_n(v_a_430_, 2);
lean_dec(v_a_426_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 0, v_a_430_);
v___x_432_ = v___x_428_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_a_430_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
v___y_415_ = v___x_432_;
v_a_416_ = v_a_430_;
goto v___jp_414_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_numApps___boxed(lean_object* v_e_435_, lean_object* v_threshold_436_, lean_object* v_a_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_Lean_Expr_numApps(v_e_435_, v_threshold_436_);
lean_dec(v_threshold_436_);
return v_res_438_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0(lean_object* v_n_439_, lean_object* v_as_440_, lean_object* v_lo_441_, lean_object* v_hi_442_, lean_object* v_w_443_, lean_object* v_hlo_444_, lean_object* v_hhi_445_){
_start:
{
lean_object* v___x_446_; 
v___x_446_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v_n_439_, v_as_440_, v_lo_441_, v_hi_442_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___boxed(lean_object* v_n_447_, lean_object* v_as_448_, lean_object* v_lo_449_, lean_object* v_hi_450_, lean_object* v_w_451_, lean_object* v_hlo_452_, lean_object* v_hhi_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0(v_n_447_, v_as_448_, v_lo_449_, v_hi_450_, v_w_451_, v_hlo_452_, v_hhi_453_);
lean_dec(v_hi_450_);
lean_dec(v_n_447_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0(lean_object* v_n_455_, lean_object* v_lo_456_, lean_object* v_hi_457_, lean_object* v_hhi_458_, lean_object* v_pivot_459_, lean_object* v_as_460_, lean_object* v_i_461_, lean_object* v_k_462_, lean_object* v_ilo_463_, lean_object* v_ik_464_, lean_object* v_w_465_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(v_hi_457_, v_pivot_459_, v_as_460_, v_i_461_, v_k_462_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___boxed(lean_object* v_n_467_, lean_object* v_lo_468_, lean_object* v_hi_469_, lean_object* v_hhi_470_, lean_object* v_pivot_471_, lean_object* v_as_472_, lean_object* v_i_473_, lean_object* v_k_474_, lean_object* v_ilo_475_, lean_object* v_ik_476_, lean_object* v_w_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0(v_n_467_, v_lo_468_, v_hi_469_, v_hhi_470_, v_pivot_471_, v_as_472_, v_i_473_, v_k_474_, v_ilo_475_, v_ik_476_, v_w_477_);
lean_dec_ref(v_pivot_471_);
lean_dec(v_hi_469_);
lean_dec(v_lo_468_);
lean_dec(v_n_467_);
return v_res_478_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_PtrSet(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_NumApps(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_PtrSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_NumApps(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Lean_Util_PtrSet(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_NumApps(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_PtrSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_NumApps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_NumApps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_NumApps(builtin);
}
#ifdef __cplusplus
}
#endif
