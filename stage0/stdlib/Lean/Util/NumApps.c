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
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_2_) == 0)
{
return v_x_1_;
}
else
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
lean_object* v_es_37_; lean_object* v___x_38_; lean_object* v_source_39_; lean_object* v_target_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v_es_37_ = lean_array_fget(v_source_33_, v_i_32_);
v___x_38_ = lean_box(0);
v_source_39_ = lean_array_fset(v_source_33_, v_i_32_, v___x_38_);
v_target_40_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5___redArg(v_target_34_, v_es_37_);
v___x_41_ = lean_unsigned_to_nat(1u);
v___x_42_ = lean_nat_add(v_i_32_, v___x_41_);
lean_dec(v_i_32_);
v_i_32_ = v___x_42_;
v_source_33_ = v_source_39_;
v_target_34_ = v_target_40_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(lean_object* v_data_44_){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v_nbuckets_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_45_ = lean_array_get_size(v_data_44_);
v___x_46_ = lean_unsigned_to_nat(2u);
v_nbuckets_47_ = lean_nat_mul(v___x_45_, v___x_46_);
v___x_48_ = lean_unsigned_to_nat(0u);
v___x_49_ = lean_box(0);
v___x_50_ = lean_mk_array(v_nbuckets_47_, v___x_49_);
v___x_51_ = lean_array_propagate_mark(v_data_44_, v___x_50_);
v___x_52_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4___redArg(v___x_48_, v_data_44_, v___x_51_);
return v___x_52_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(lean_object* v_a_53_, lean_object* v_x_54_){
_start:
{
if (lean_obj_tag(v_x_54_) == 0)
{
uint8_t v___x_55_; 
v___x_55_ = 0;
return v___x_55_;
}
else
{
lean_object* v_key_56_; lean_object* v_tail_57_; size_t v___x_58_; size_t v___x_59_; uint8_t v___x_60_; 
v_key_56_ = lean_ctor_get(v_x_54_, 0);
v_tail_57_ = lean_ctor_get(v_x_54_, 2);
v___x_58_ = lean_ptr_addr(v_key_56_);
v___x_59_ = lean_ptr_addr(v_a_53_);
v___x_60_ = lean_usize_dec_eq(v___x_58_, v___x_59_);
if (v___x_60_ == 0)
{
v_x_54_ = v_tail_57_;
goto _start;
}
else
{
return v___x_60_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg___boxed(lean_object* v_a_62_, lean_object* v_x_63_){
_start:
{
uint8_t v_res_64_; lean_object* v_r_65_; 
v_res_64_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_62_, v_x_63_);
lean_dec(v_x_63_);
lean_dec_ref(v_a_62_);
v_r_65_ = lean_box(v_res_64_);
return v_r_65_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(lean_object* v_m_66_, lean_object* v_a_67_, lean_object* v_b_68_){
_start:
{
lean_object* v_size_69_; lean_object* v_buckets_70_; lean_object* v___x_71_; size_t v___x_72_; uint64_t v___x_73_; uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v_fold_78_; uint64_t v___x_79_; uint64_t v___x_80_; uint64_t v___x_81_; size_t v___x_82_; size_t v___x_83_; size_t v___x_84_; size_t v___x_85_; size_t v___x_86_; lean_object* v_bkt_87_; uint8_t v___x_88_; 
v_size_69_ = lean_ctor_get(v_m_66_, 0);
v_buckets_70_ = lean_ctor_get(v_m_66_, 1);
v___x_71_ = lean_array_get_size(v_buckets_70_);
v___x_72_ = lean_ptr_addr(v_a_67_);
v___x_73_ = lean_usize_to_uint64(v___x_72_);
v___x_74_ = 11ULL;
v___x_75_ = lean_uint64_mix_hash(v___x_73_, v___x_74_);
v___x_76_ = 32ULL;
v___x_77_ = lean_uint64_shift_right(v___x_75_, v___x_76_);
v_fold_78_ = lean_uint64_xor(v___x_75_, v___x_77_);
v___x_79_ = 16ULL;
v___x_80_ = lean_uint64_shift_right(v_fold_78_, v___x_79_);
v___x_81_ = lean_uint64_xor(v_fold_78_, v___x_80_);
v___x_82_ = lean_uint64_to_usize(v___x_81_);
v___x_83_ = lean_usize_of_nat(v___x_71_);
v___x_84_ = ((size_t)1ULL);
v___x_85_ = lean_usize_sub(v___x_83_, v___x_84_);
v___x_86_ = lean_usize_land(v___x_82_, v___x_85_);
v_bkt_87_ = lean_array_uget_borrowed(v_buckets_70_, v___x_86_);
v___x_88_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_67_, v_bkt_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_109_; 
lean_inc_ref(v_buckets_70_);
lean_inc(v_size_69_);
v_isSharedCheck_109_ = !lean_is_exclusive(v_m_66_);
if (v_isSharedCheck_109_ == 0)
{
lean_object* v_unused_110_; lean_object* v_unused_111_; 
v_unused_110_ = lean_ctor_get(v_m_66_, 1);
lean_dec(v_unused_110_);
v_unused_111_ = lean_ctor_get(v_m_66_, 0);
lean_dec(v_unused_111_);
v___x_90_ = v_m_66_;
v_isShared_91_ = v_isSharedCheck_109_;
goto v_resetjp_89_;
}
else
{
lean_dec(v_m_66_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_109_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_92_; lean_object* v_size_x27_93_; lean_object* v___x_94_; lean_object* v_buckets_x27_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; uint8_t v___x_101_; 
v___x_92_ = lean_unsigned_to_nat(1u);
v_size_x27_93_ = lean_nat_add(v_size_69_, v___x_92_);
lean_dec(v_size_69_);
lean_inc(v_bkt_87_);
v___x_94_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_94_, 0, v_a_67_);
lean_ctor_set(v___x_94_, 1, v_b_68_);
lean_ctor_set(v___x_94_, 2, v_bkt_87_);
v_buckets_x27_95_ = lean_array_uset(v_buckets_70_, v___x_86_, v___x_94_);
v___x_96_ = lean_unsigned_to_nat(4u);
v___x_97_ = lean_nat_mul(v_size_x27_93_, v___x_96_);
v___x_98_ = lean_unsigned_to_nat(3u);
v___x_99_ = lean_nat_div(v___x_97_, v___x_98_);
lean_dec(v___x_97_);
v___x_100_ = lean_array_get_size(v_buckets_x27_95_);
v___x_101_ = lean_nat_dec_le(v___x_99_, v___x_100_);
lean_dec(v___x_99_);
if (v___x_101_ == 0)
{
lean_object* v_val_102_; lean_object* v___x_104_; 
v_val_102_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(v_buckets_x27_95_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v_val_102_);
lean_ctor_set(v___x_90_, 0, v_size_x27_93_);
v___x_104_ = v___x_90_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v_size_x27_93_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v_val_102_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
else
{
lean_object* v___x_107_; 
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 1, v_buckets_x27_95_);
lean_ctor_set(v___x_90_, 0, v_size_x27_93_);
v___x_107_ = v___x_90_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_size_x27_93_);
lean_ctor_set(v_reuseFailAlloc_108_, 1, v_buckets_x27_95_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
}
else
{
lean_dec(v_b_68_);
lean_dec_ref(v_a_67_);
return v_m_66_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(lean_object* v_m_112_, lean_object* v_a_113_){
_start:
{
lean_object* v_buckets_114_; lean_object* v___x_115_; size_t v___x_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; uint64_t v___x_121_; uint64_t v_fold_122_; uint64_t v___x_123_; uint64_t v___x_124_; uint64_t v___x_125_; size_t v___x_126_; size_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v_buckets_114_ = lean_ctor_get(v_m_112_, 1);
v___x_115_ = lean_array_get_size(v_buckets_114_);
v___x_116_ = lean_ptr_addr(v_a_113_);
v___x_117_ = lean_usize_to_uint64(v___x_116_);
v___x_118_ = 11ULL;
v___x_119_ = lean_uint64_mix_hash(v___x_117_, v___x_118_);
v___x_120_ = 32ULL;
v___x_121_ = lean_uint64_shift_right(v___x_119_, v___x_120_);
v_fold_122_ = lean_uint64_xor(v___x_119_, v___x_121_);
v___x_123_ = 16ULL;
v___x_124_ = lean_uint64_shift_right(v_fold_122_, v___x_123_);
v___x_125_ = lean_uint64_xor(v_fold_122_, v___x_124_);
v___x_126_ = lean_uint64_to_usize(v___x_125_);
v___x_127_ = lean_usize_of_nat(v___x_115_);
v___x_128_ = ((size_t)1ULL);
v___x_129_ = lean_usize_sub(v___x_127_, v___x_128_);
v___x_130_ = lean_usize_land(v___x_126_, v___x_129_);
v___x_131_ = lean_array_uget_borrowed(v_buckets_114_, v___x_130_);
v___x_132_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_113_, v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg___boxed(lean_object* v_m_133_, lean_object* v_a_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(v_m_133_, v_a_134_);
lean_dec_ref(v_a_134_);
lean_dec_ref(v_m_133_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_NumApps_visit(lean_object* v_e_139_, lean_object* v_a_140_){
_start:
{
lean_object* v_d_142_; lean_object* v_b_143_; lean_object* v___y_144_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v_visited_170_; lean_object* v_counters_171_; lean_object* v___y_172_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v_f_181_; lean_object* v_args_182_; lean_object* v___y_183_; lean_object* v_visited_190_; lean_object* v_counters_191_; uint8_t v___x_192_; 
v_visited_190_ = lean_ctor_get(v_a_140_, 0);
v_counters_191_ = lean_ctor_get(v_a_140_, 1);
v___x_192_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(v_visited_190_, v_e_139_);
if (v___x_192_ == 0)
{
lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_223_; 
lean_inc(v_counters_191_);
lean_inc_ref(v_visited_190_);
v_isSharedCheck_223_ = !lean_is_exclusive(v_a_140_);
if (v_isSharedCheck_223_ == 0)
{
lean_object* v_unused_224_; lean_object* v_unused_225_; 
v_unused_224_ = lean_ctor_get(v_a_140_, 1);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_a_140_, 0);
lean_dec(v_unused_225_);
v___x_194_ = v_a_140_;
v_isShared_195_ = v_isSharedCheck_223_;
goto v_resetjp_193_;
}
else
{
lean_dec(v_a_140_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_223_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_196_ = lean_box(0);
lean_inc_ref(v_e_139_);
v___x_197_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(v_visited_190_, v_e_139_, v___x_196_);
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 0, v___x_197_);
v___x_199_ = v___x_194_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_counters_191_);
v___x_199_ = v_reuseFailAlloc_222_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
switch(lean_obj_tag(v_e_139_))
{
case 7:
{
lean_object* v_binderType_200_; lean_object* v_body_201_; 
v_binderType_200_ = lean_ctor_get(v_e_139_, 1);
lean_inc_ref(v_binderType_200_);
v_body_201_ = lean_ctor_get(v_e_139_, 2);
lean_inc_ref(v_body_201_);
lean_dec_ref_known(v_e_139_, 3);
v_d_142_ = v_binderType_200_;
v_b_143_ = v_body_201_;
v___y_144_ = v___x_199_;
goto v___jp_141_;
}
case 6:
{
lean_object* v_binderType_202_; lean_object* v_body_203_; 
v_binderType_202_ = lean_ctor_get(v_e_139_, 1);
lean_inc_ref(v_binderType_202_);
v_body_203_ = lean_ctor_get(v_e_139_, 2);
lean_inc_ref(v_body_203_);
lean_dec_ref_known(v_e_139_, 3);
v_d_142_ = v_binderType_202_;
v_b_143_ = v_body_203_;
v___y_144_ = v___x_199_;
goto v___jp_141_;
}
case 10:
{
lean_object* v_expr_204_; 
v_expr_204_ = lean_ctor_get(v_e_139_, 1);
lean_inc_ref(v_expr_204_);
lean_dec_ref_known(v_e_139_, 2);
v_e_139_ = v_expr_204_;
v_a_140_ = v___x_199_;
goto _start;
}
case 8:
{
lean_object* v_type_206_; lean_object* v_value_207_; lean_object* v_body_208_; lean_object* v___x_209_; lean_object* v_snd_210_; lean_object* v___x_211_; lean_object* v_snd_212_; 
v_type_206_ = lean_ctor_get(v_e_139_, 1);
lean_inc_ref(v_type_206_);
v_value_207_ = lean_ctor_get(v_e_139_, 2);
lean_inc_ref(v_value_207_);
v_body_208_ = lean_ctor_get(v_e_139_, 3);
lean_inc_ref(v_body_208_);
lean_dec_ref_known(v_e_139_, 4);
v___x_209_ = l_Lean_Expr_NumApps_visit(v_type_206_, v___x_199_);
v_snd_210_ = lean_ctor_get(v___x_209_, 1);
lean_inc(v_snd_210_);
lean_dec_ref(v___x_209_);
v___x_211_ = l_Lean_Expr_NumApps_visit(v_value_207_, v_snd_210_);
v_snd_212_ = lean_ctor_get(v___x_211_, 1);
lean_inc(v_snd_212_);
lean_dec_ref(v___x_211_);
v_e_139_ = v_body_208_;
v_a_140_ = v_snd_212_;
goto _start;
}
case 5:
{
lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_214_ = l_Lean_Expr_getAppFn(v_e_139_);
v___x_215_ = l_Lean_Expr_isApp(v_e_139_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; 
lean_dec_ref_known(v_e_139_, 2);
v___x_216_ = ((lean_object*)(l_Lean_Expr_NumApps_visit___closed__0));
v_f_181_ = v___x_214_;
v_args_182_ = v___x_216_;
v___y_183_ = v___x_199_;
goto v___jp_180_;
}
else
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = l_Lean_Expr_getAppNumArgs(v_e_139_);
v___x_218_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_217_, v_e_139_);
lean_dec_ref_known(v_e_139_, 2);
lean_dec(v___x_217_);
v_f_181_ = v___x_214_;
v_args_182_ = v___x_218_;
v___y_183_ = v___x_199_;
goto v___jp_180_;
}
}
case 11:
{
lean_object* v_struct_219_; 
v_struct_219_ = lean_ctor_get(v_e_139_, 2);
lean_inc_ref(v_struct_219_);
lean_dec_ref_known(v_e_139_, 3);
v_e_139_ = v_struct_219_;
v_a_140_ = v___x_199_;
goto _start;
}
default: 
{
lean_object* v___x_221_; 
lean_dec_ref(v_e_139_);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_196_);
lean_ctor_set(v___x_221_, 1, v___x_199_);
return v___x_221_;
}
}
}
}
}
else
{
lean_object* v___x_226_; lean_object* v___x_227_; 
lean_dec_ref(v_e_139_);
v___x_226_ = lean_box(0);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v_a_140_);
return v___x_227_;
}
v___jp_141_:
{
lean_object* v___x_145_; lean_object* v_snd_146_; 
v___x_145_ = l_Lean_Expr_NumApps_visit(v_d_142_, v___y_144_);
v_snd_146_ = lean_ctor_get(v___x_145_, 1);
lean_inc(v_snd_146_);
lean_dec_ref(v___x_145_);
v_e_139_ = v_b_143_;
v_a_140_ = v_snd_146_;
goto _start;
}
v___jp_148_:
{
lean_object* v___x_152_; lean_object* v_snd_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_167_; 
v___x_152_ = l_Lean_Expr_NumApps_visit(v___y_150_, v___y_151_);
v_snd_153_ = lean_ctor_get(v___x_152_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_152_);
if (v_isSharedCheck_167_ == 0)
{
lean_object* v_unused_168_; 
v_unused_168_ = lean_ctor_get(v___x_152_, 0);
lean_dec(v_unused_168_);
v___x_155_ = v___x_152_;
v_isShared_156_ = v_isSharedCheck_167_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_snd_153_);
lean_dec(v___x_152_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_167_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = lean_array_get_size(v___y_149_);
v___x_159_ = lean_box(0);
v___x_160_ = lean_nat_dec_lt(v___x_157_, v___x_158_);
if (v___x_160_ == 0)
{
lean_object* v___x_162_; 
lean_dec_ref(v___y_149_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 0, v___x_159_);
v___x_162_ = v___x_155_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_snd_153_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
else
{
size_t v___x_164_; size_t v___x_165_; lean_object* v___x_166_; 
lean_del_object(v___x_155_);
v___x_164_ = ((size_t)0ULL);
v___x_165_ = lean_usize_of_nat(v___x_158_);
v___x_166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(v___y_149_, v___x_164_, v___x_165_, v___x_159_, v_snd_153_);
lean_dec_ref(v___y_149_);
return v___x_166_;
}
}
}
v___jp_169_:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_176_ = lean_unsigned_to_nat(1u);
v___x_177_ = lean_nat_add(v___y_175_, v___x_176_);
lean_dec(v___y_175_);
v___x_178_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___y_172_, v___x_177_, v_counters_171_);
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v_visited_170_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
v___y_149_ = v___y_173_;
v___y_150_ = v___y_174_;
v___y_151_ = v___x_179_;
goto v___jp_148_;
}
v___jp_180_:
{
if (lean_obj_tag(v_f_181_) == 4)
{
lean_object* v_declName_184_; lean_object* v_visited_185_; lean_object* v_counters_186_; lean_object* v___x_187_; 
v_declName_184_ = lean_ctor_get(v_f_181_, 0);
lean_inc(v_declName_184_);
v_visited_185_ = lean_ctor_get(v___y_183_, 0);
lean_inc_ref(v_visited_185_);
v_counters_186_ = lean_ctor_get(v___y_183_, 1);
lean_inc(v_counters_186_);
lean_dec_ref(v___y_183_);
v___x_187_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_counters_186_, v_declName_184_);
if (lean_obj_tag(v___x_187_) == 0)
{
lean_object* v___x_188_; 
v___x_188_ = lean_unsigned_to_nat(0u);
v_visited_170_ = v_visited_185_;
v_counters_171_ = v_counters_186_;
v___y_172_ = v_declName_184_;
v___y_173_ = v_args_182_;
v___y_174_ = v_f_181_;
v___y_175_ = v___x_188_;
goto v___jp_169_;
}
else
{
lean_object* v_val_189_; 
v_val_189_ = lean_ctor_get(v___x_187_, 0);
lean_inc(v_val_189_);
lean_dec_ref_known(v___x_187_, 1);
v_visited_170_ = v_visited_185_;
v_counters_171_ = v_counters_186_;
v___y_172_ = v_declName_184_;
v___y_173_ = v_args_182_;
v___y_174_ = v_f_181_;
v___y_175_ = v_val_189_;
goto v___jp_169_;
}
}
else
{
v___y_149_ = v_args_182_;
v___y_150_ = v_f_181_;
v___y_151_ = v___y_183_;
goto v___jp_148_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(lean_object* v_as_228_, size_t v_i_229_, size_t v_stop_230_, lean_object* v_b_231_, lean_object* v___y_232_){
_start:
{
uint8_t v___x_233_; 
v___x_233_ = lean_usize_dec_eq(v_i_229_, v_stop_230_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v_fst_236_; lean_object* v_snd_237_; size_t v___x_238_; size_t v___x_239_; 
v___x_234_ = lean_array_uget_borrowed(v_as_228_, v_i_229_);
lean_inc(v___x_234_);
v___x_235_ = l_Lean_Expr_NumApps_visit(v___x_234_, v___y_232_);
v_fst_236_ = lean_ctor_get(v___x_235_, 0);
lean_inc(v_fst_236_);
v_snd_237_ = lean_ctor_get(v___x_235_, 1);
lean_inc(v_snd_237_);
lean_dec_ref(v___x_235_);
v___x_238_ = ((size_t)1ULL);
v___x_239_ = lean_usize_add(v_i_229_, v___x_238_);
v_i_229_ = v___x_239_;
v_b_231_ = v_fst_236_;
v___y_232_ = v_snd_237_;
goto _start;
}
else
{
lean_object* v___x_241_; 
v___x_241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_241_, 0, v_b_231_);
lean_ctor_set(v___x_241_, 1, v___y_232_);
return v___x_241_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0___boxed(lean_object* v_as_242_, lean_object* v_i_243_, lean_object* v_stop_244_, lean_object* v_b_245_, lean_object* v___y_246_){
_start:
{
size_t v_i_boxed_247_; size_t v_stop_boxed_248_; lean_object* v_res_249_; 
v_i_boxed_247_ = lean_unbox_usize(v_i_243_);
lean_dec(v_i_243_);
v_stop_boxed_248_ = lean_unbox_usize(v_stop_244_);
lean_dec(v_stop_244_);
v_res_249_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Expr_NumApps_visit_spec__0(v_as_242_, v_i_boxed_247_, v_stop_boxed_248_, v_b_245_, v___y_246_);
lean_dec_ref(v_as_242_);
return v_res_249_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1(lean_object* v_00_u03b2_250_, lean_object* v_m_251_, lean_object* v_a_252_){
_start:
{
uint8_t v___x_253_; 
v___x_253_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___redArg(v_m_251_, v_a_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1___boxed(lean_object* v_00_u03b2_254_, lean_object* v_m_255_, lean_object* v_a_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1(v_00_u03b2_254_, v_m_255_, v_a_256_);
lean_dec_ref(v_a_256_);
lean_dec_ref(v_m_255_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2(lean_object* v_00_u03b2_259_, lean_object* v_m_260_, lean_object* v_a_261_, lean_object* v_b_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2___redArg(v_m_260_, v_a_261_, v_b_262_);
return v___x_263_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1(lean_object* v_00_u03b2_264_, lean_object* v_a_265_, lean_object* v_x_266_){
_start:
{
uint8_t v___x_267_; 
v___x_267_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___redArg(v_a_265_, v_x_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1___boxed(lean_object* v_00_u03b2_268_, lean_object* v_a_269_, lean_object* v_x_270_){
_start:
{
uint8_t v_res_271_; lean_object* v_r_272_; 
v_res_271_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Expr_NumApps_visit_spec__1_spec__1(v_00_u03b2_268_, v_a_269_, v_x_270_);
lean_dec(v_x_270_);
lean_dec_ref(v_a_269_);
v_r_272_ = lean_box(v_res_271_);
return v_r_272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3(lean_object* v_00_u03b2_273_, lean_object* v_data_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3___redArg(v_data_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_276_, lean_object* v_i_277_, lean_object* v_source_278_, lean_object* v_target_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4___redArg(v_i_277_, v_source_278_, v_target_279_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_281_, lean_object* v_x_282_, lean_object* v_x_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Expr_NumApps_visit_spec__2_spec__3_spec__4_spec__5___redArg(v_x_282_, v_x_283_);
return v___x_284_;
}
}
static lean_object* _init_l_Lean_Expr_NumApps_main___closed__0(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_unsigned_to_nat(64u);
v___x_286_ = l_Lean_mkPtrSet___redArg(v___x_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_Expr_NumApps_main___closed__1(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_287_ = lean_box(1);
v___x_288_ = lean_obj_once(&l_Lean_Expr_NumApps_main___closed__0, &l_Lean_Expr_NumApps_main___closed__0_once, _init_l_Lean_Expr_NumApps_main___closed__0);
v___x_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_287_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_NumApps_main(lean_object* v_e_290_){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v_snd_293_; lean_object* v_counters_294_; 
v___x_291_ = lean_obj_once(&l_Lean_Expr_NumApps_main___closed__1, &l_Lean_Expr_NumApps_main___closed__1_once, _init_l_Lean_Expr_NumApps_main___closed__1);
v___x_292_ = l_Lean_Expr_NumApps_visit(v_e_290_, v___x_291_);
v_snd_293_ = lean_ctor_get(v___x_292_, 1);
lean_inc(v_snd_293_);
lean_dec_ref(v___x_292_);
v_counters_294_ = lean_ctor_get(v_snd_293_, 1);
lean_inc(v_counters_294_);
lean_dec(v_snd_293_);
return v_counters_294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_NumApps_0__Lean_Expr_numApps_unsafe__1(lean_object* v_e_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = l_Lean_Expr_NumApps_main(v_e_295_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(lean_object* v_threshold_297_, lean_object* v_init_298_, lean_object* v_x_299_){
_start:
{
if (lean_obj_tag(v_x_299_) == 0)
{
lean_object* v_k_301_; lean_object* v_v_302_; lean_object* v_l_303_; lean_object* v_r_304_; lean_object* v___x_305_; lean_object* v_a_306_; lean_object* v_a_307_; uint8_t v___x_308_; 
v_k_301_ = lean_ctor_get(v_x_299_, 1);
v_v_302_ = lean_ctor_get(v_x_299_, 2);
v_l_303_ = lean_ctor_get(v_x_299_, 3);
v_r_304_ = lean_ctor_get(v_x_299_, 4);
v___x_305_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(v_threshold_297_, v_init_298_, v_l_303_);
v_a_306_ = lean_ctor_get(v___x_305_, 0);
lean_inc(v_a_306_);
lean_dec_ref(v___x_305_);
v_a_307_ = lean_ctor_get(v_a_306_, 0);
lean_inc(v_a_307_);
lean_dec(v_a_306_);
v___x_308_ = lean_nat_dec_lt(v_threshold_297_, v_v_302_);
if (v___x_308_ == 0)
{
v_init_298_ = v_a_307_;
v_x_299_ = v_r_304_;
goto _start;
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; 
lean_inc(v_v_302_);
lean_inc(v_k_301_);
v___x_310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_310_, 0, v_k_301_);
lean_ctor_set(v___x_310_, 1, v_v_302_);
v___x_311_ = lean_array_push(v_a_307_, v___x_310_);
v_init_298_ = v___x_311_;
v_x_299_ = v_r_304_;
goto _start;
}
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_313_, 0, v_init_298_);
v___x_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1___boxed(lean_object* v_threshold_315_, lean_object* v_init_316_, lean_object* v_x_317_, lean_object* v___y_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(v_threshold_315_, v_init_316_, v_x_317_);
lean_dec(v_x_317_);
lean_dec(v_threshold_315_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(lean_object* v_hi_320_, lean_object* v_pivot_321_, lean_object* v_as_322_, lean_object* v_i_323_, lean_object* v_k_324_){
_start:
{
uint8_t v___x_325_; 
v___x_325_ = lean_nat_dec_lt(v_k_324_, v_hi_320_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; 
lean_dec(v_k_324_);
v___x_326_ = lean_array_fswap(v_as_322_, v_i_323_, v_hi_320_);
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v_i_323_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
return v___x_327_;
}
else
{
lean_object* v_snd_328_; lean_object* v___x_329_; lean_object* v_snd_330_; uint8_t v___x_331_; 
v_snd_328_ = lean_ctor_get(v_pivot_321_, 1);
v___x_329_ = lean_array_fget_borrowed(v_as_322_, v_k_324_);
v_snd_330_ = lean_ctor_get(v___x_329_, 1);
v___x_331_ = lean_nat_dec_lt(v_snd_328_, v_snd_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_unsigned_to_nat(1u);
v___x_333_ = lean_nat_add(v_k_324_, v___x_332_);
lean_dec(v_k_324_);
v_k_324_ = v___x_333_;
goto _start;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_335_ = lean_array_fswap(v_as_322_, v_i_323_, v_k_324_);
v___x_336_ = lean_unsigned_to_nat(1u);
v___x_337_ = lean_nat_add(v_i_323_, v___x_336_);
lean_dec(v_i_323_);
v___x_338_ = lean_nat_add(v_k_324_, v___x_336_);
lean_dec(v_k_324_);
v_as_322_ = v___x_335_;
v_i_323_ = v___x_337_;
v_k_324_ = v___x_338_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg___boxed(lean_object* v_hi_340_, lean_object* v_pivot_341_, lean_object* v_as_342_, lean_object* v_i_343_, lean_object* v_k_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(v_hi_340_, v_pivot_341_, v_as_342_, v_i_343_, v_k_344_);
lean_dec_ref(v_pivot_341_);
lean_dec(v_hi_340_);
return v_res_345_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(lean_object* v_a_346_, lean_object* v_b_347_){
_start:
{
lean_object* v_snd_348_; lean_object* v_snd_349_; uint8_t v___x_350_; 
v_snd_348_ = lean_ctor_get(v_b_347_, 1);
v_snd_349_ = lean_ctor_get(v_a_346_, 1);
v___x_350_ = lean_nat_dec_lt(v_snd_348_, v_snd_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0___boxed(lean_object* v_a_351_, lean_object* v_b_352_){
_start:
{
uint8_t v_res_353_; lean_object* v_r_354_; 
v_res_353_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v_a_351_, v_b_352_);
lean_dec_ref(v_b_352_);
lean_dec_ref(v_a_351_);
v_r_354_ = lean_box(v_res_353_);
return v_r_354_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(lean_object* v_n_355_, lean_object* v_as_356_, lean_object* v_lo_357_, lean_object* v_hi_358_){
_start:
{
lean_object* v___y_360_; uint8_t v___x_370_; 
v___x_370_ = lean_nat_dec_lt(v_lo_357_, v_hi_358_);
if (v___x_370_ == 0)
{
lean_dec(v_lo_357_);
return v_as_356_;
}
else
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_mid_373_; lean_object* v___y_375_; lean_object* v___y_381_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_371_ = lean_nat_add(v_lo_357_, v_hi_358_);
v___x_372_ = lean_unsigned_to_nat(1u);
v_mid_373_ = lean_nat_shiftr(v___x_371_, v___x_372_);
lean_dec(v___x_371_);
v___x_386_ = lean_array_fget_borrowed(v_as_356_, v_mid_373_);
v___x_387_ = lean_array_fget_borrowed(v_as_356_, v_lo_357_);
v___x_388_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v___x_386_, v___x_387_);
if (v___x_388_ == 0)
{
v___y_381_ = v_as_356_;
goto v___jp_380_;
}
else
{
lean_object* v___x_389_; 
v___x_389_ = lean_array_fswap(v_as_356_, v_lo_357_, v_mid_373_);
v___y_381_ = v___x_389_;
goto v___jp_380_;
}
v___jp_374_:
{
lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_376_ = lean_array_fget_borrowed(v___y_375_, v_mid_373_);
v___x_377_ = lean_array_fget_borrowed(v___y_375_, v_hi_358_);
v___x_378_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v___x_376_, v___x_377_);
if (v___x_378_ == 0)
{
lean_dec(v_mid_373_);
v___y_360_ = v___y_375_;
goto v___jp_359_;
}
else
{
lean_object* v___x_379_; 
v___x_379_ = lean_array_fswap(v___y_375_, v_mid_373_, v_hi_358_);
lean_dec(v_mid_373_);
v___y_360_ = v___x_379_;
goto v___jp_359_;
}
}
v___jp_380_:
{
lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v___x_382_ = lean_array_fget_borrowed(v___y_381_, v_hi_358_);
v___x_383_ = lean_array_fget_borrowed(v___y_381_, v_lo_357_);
v___x_384_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___lam__0(v___x_382_, v___x_383_);
if (v___x_384_ == 0)
{
v___y_375_ = v___y_381_;
goto v___jp_374_;
}
else
{
lean_object* v___x_385_; 
v___x_385_ = lean_array_fswap(v___y_381_, v_lo_357_, v_hi_358_);
v___y_375_ = v___x_385_;
goto v___jp_374_;
}
}
}
v___jp_359_:
{
lean_object* v_pivot_361_; lean_object* v___x_362_; lean_object* v_fst_363_; lean_object* v_snd_364_; uint8_t v___x_365_; 
v_pivot_361_ = lean_array_fget(v___y_360_, v_hi_358_);
lean_inc_n(v_lo_357_, 2);
v___x_362_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(v_hi_358_, v_pivot_361_, v___y_360_, v_lo_357_, v_lo_357_);
lean_dec(v_pivot_361_);
v_fst_363_ = lean_ctor_get(v___x_362_, 0);
lean_inc(v_fst_363_);
v_snd_364_ = lean_ctor_get(v___x_362_, 1);
lean_inc(v_snd_364_);
lean_dec_ref(v___x_362_);
v___x_365_ = lean_nat_dec_le(v_hi_358_, v_fst_363_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_366_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v_n_355_, v_snd_364_, v_lo_357_, v_fst_363_);
v___x_367_ = lean_unsigned_to_nat(1u);
v___x_368_ = lean_nat_add(v_fst_363_, v___x_367_);
lean_dec(v_fst_363_);
v_as_356_ = v___x_366_;
v_lo_357_ = v___x_368_;
goto _start;
}
else
{
lean_dec(v_fst_363_);
lean_dec(v_lo_357_);
return v_snd_364_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg___boxed(lean_object* v_n_390_, lean_object* v_as_391_, lean_object* v_lo_392_, lean_object* v_hi_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v_n_390_, v_as_391_, v_lo_392_, v_hi_393_);
lean_dec(v_hi_393_);
lean_dec(v_n_390_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_numApps(lean_object* v_e_397_, lean_object* v_threshold_398_){
_start:
{
lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_408_; lean_object* v___y_409_; lean_object* v___y_410_; lean_object* v___y_411_; lean_object* v___y_414_; lean_object* v_a_415_; lean_object* v_counters_422_; lean_object* v_result_423_; lean_object* v___x_424_; lean_object* v_a_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_433_; 
v_counters_422_ = l_Lean_Expr_NumApps_main(v_e_397_);
v_result_423_ = ((lean_object*)(l_Lean_Expr_numApps___closed__0));
v___x_424_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Expr_numApps_spec__1(v_threshold_398_, v_result_423_, v_counters_422_);
lean_dec(v_counters_422_);
v_a_425_ = lean_ctor_get(v___x_424_, 0);
v_isSharedCheck_433_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_433_ == 0)
{
v___x_427_ = v___x_424_;
v_isShared_428_ = v_isSharedCheck_433_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_a_425_);
lean_dec(v___x_424_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_433_;
goto v_resetjp_426_;
}
v___jp_400_:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v___y_402_, v___y_403_, v___y_401_, v___y_404_);
lean_dec(v___y_404_);
lean_dec(v___y_402_);
v___x_406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_406_, 0, v___x_405_);
return v___x_406_;
}
v___jp_407_:
{
uint8_t v___x_412_; 
v___x_412_ = lean_nat_dec_le(v___y_411_, v___y_410_);
if (v___x_412_ == 0)
{
lean_dec(v___y_410_);
lean_inc(v___y_411_);
v___y_401_ = v___y_411_;
v___y_402_ = v___y_408_;
v___y_403_ = v___y_409_;
v___y_404_ = v___y_411_;
goto v___jp_400_;
}
else
{
v___y_401_ = v___y_411_;
v___y_402_ = v___y_408_;
v___y_403_ = v___y_409_;
v___y_404_ = v___y_410_;
goto v___jp_400_;
}
}
v___jp_413_:
{
lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_416_ = lean_array_get_size(v_a_415_);
v___x_417_ = lean_unsigned_to_nat(0u);
v___x_418_ = lean_nat_dec_eq(v___x_416_, v___x_417_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; 
lean_dec_ref(v___y_414_);
v___x_419_ = lean_unsigned_to_nat(1u);
v___x_420_ = lean_nat_sub(v___x_416_, v___x_419_);
v___x_421_ = lean_nat_dec_le(v___x_417_, v___x_420_);
if (v___x_421_ == 0)
{
lean_inc(v___x_420_);
v___y_408_ = v___x_416_;
v___y_409_ = v_a_415_;
v___y_410_ = v___x_420_;
v___y_411_ = v___x_420_;
goto v___jp_407_;
}
else
{
v___y_408_ = v___x_416_;
v___y_409_ = v_a_415_;
v___y_410_ = v___x_420_;
v___y_411_ = v___x_417_;
goto v___jp_407_;
}
}
else
{
lean_dec_ref(v_a_415_);
return v___y_414_;
}
}
v_resetjp_426_:
{
lean_object* v_a_429_; lean_object* v___x_431_; 
v_a_429_ = lean_ctor_get(v_a_425_, 0);
lean_inc_n(v_a_429_, 2);
lean_dec(v_a_425_);
if (v_isShared_428_ == 0)
{
lean_ctor_set(v___x_427_, 0, v_a_429_);
v___x_431_ = v___x_427_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_a_429_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
v___y_414_ = v___x_431_;
v_a_415_ = v_a_429_;
goto v___jp_413_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_numApps___boxed(lean_object* v_e_434_, lean_object* v_threshold_435_, lean_object* v_a_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_Expr_numApps(v_e_434_, v_threshold_435_);
lean_dec(v_threshold_435_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0(lean_object* v_n_438_, lean_object* v_as_439_, lean_object* v_lo_440_, lean_object* v_hi_441_, lean_object* v_w_442_, lean_object* v_hlo_443_, lean_object* v_hhi_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___redArg(v_n_438_, v_as_439_, v_lo_440_, v_hi_441_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0___boxed(lean_object* v_n_446_, lean_object* v_as_447_, lean_object* v_lo_448_, lean_object* v_hi_449_, lean_object* v_w_450_, lean_object* v_hlo_451_, lean_object* v_hhi_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0(v_n_446_, v_as_447_, v_lo_448_, v_hi_449_, v_w_450_, v_hlo_451_, v_hhi_452_);
lean_dec(v_hi_449_);
lean_dec(v_n_446_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0(lean_object* v_n_454_, lean_object* v_lo_455_, lean_object* v_hi_456_, lean_object* v_hhi_457_, lean_object* v_pivot_458_, lean_object* v_as_459_, lean_object* v_i_460_, lean_object* v_k_461_, lean_object* v_ilo_462_, lean_object* v_ik_463_, lean_object* v_w_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___redArg(v_hi_456_, v_pivot_458_, v_as_459_, v_i_460_, v_k_461_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0___boxed(lean_object* v_n_466_, lean_object* v_lo_467_, lean_object* v_hi_468_, lean_object* v_hhi_469_, lean_object* v_pivot_470_, lean_object* v_as_471_, lean_object* v_i_472_, lean_object* v_k_473_, lean_object* v_ilo_474_, lean_object* v_ik_475_, lean_object* v_w_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Expr_numApps_spec__0_spec__0(v_n_466_, v_lo_467_, v_hi_468_, v_hhi_469_, v_pivot_470_, v_as_471_, v_i_472_, v_k_473_, v_ilo_474_, v_ik_475_, v_w_476_);
lean_dec_ref(v_pivot_470_);
lean_dec(v_hi_468_);
lean_dec(v_lo_467_);
lean_dec(v_n_466_);
return v_res_477_;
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
