// Lean compiler output
// Module: Lean.Util.CollectMVars
// Imports: public import Lean.Expr public import Lean.Meta.Sym.ExprPtr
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
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_MVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_CollectMVars_State_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectMVars_State_empty___closed__0;
static lean_once_cell_t l_Lean_CollectMVars_State_empty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectMVars_State_empty___closed__1;
static const lean_array_object l_Lean_CollectMVars_State_empty___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CollectMVars_State_empty___closed__2 = (const lean_object*)&l_Lean_CollectMVars_State_empty___closed__2_value;
static lean_once_cell_t l_Lean_CollectMVars_State_empty___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectMVars_State_empty___closed__3;
LEAN_EXPORT lean_object* l_Lean_CollectMVars_State_empty;
LEAN_EXPORT lean_object* l_Lean_CollectMVars_instEmptyCollectionState;
LEAN_EXPORT lean_object* l_Lean_CollectMVars_instInhabitedState;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectMVars_main(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectMVars_visit(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_collectMVars(lean_object*, lean_object*);
static lean_object* _init_l_Lean_CollectMVars_State_empty___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_CollectMVars_State_empty___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_CollectMVars_State_empty___closed__0, &l_Lean_CollectMVars_State_empty___closed__0_once, _init_l_Lean_CollectMVars_State_empty___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_CollectMVars_State_empty___closed__3(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_9_ = ((lean_object*)(l_Lean_CollectMVars_State_empty___closed__2));
v___x_10_ = lean_box(1);
v___x_11_ = lean_obj_once(&l_Lean_CollectMVars_State_empty___closed__1, &l_Lean_CollectMVars_State_empty___closed__1_once, _init_l_Lean_CollectMVars_State_empty___closed__1);
v___x_12_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_10_);
lean_ctor_set(v___x_12_, 2, v___x_9_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_CollectMVars_State_empty(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l_Lean_CollectMVars_State_empty___closed__3, &l_Lean_CollectMVars_State_empty___closed__3_once, _init_l_Lean_CollectMVars_State_empty___closed__3);
return v___x_13_;
}
}
static lean_object* _init_l_Lean_CollectMVars_instEmptyCollectionState(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_CollectMVars_State_empty;
return v___x_14_;
}
}
static lean_object* _init_l_Lean_CollectMVars_instInhabitedState(void){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = l_Lean_CollectMVars_State_empty;
return v___x_15_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg(lean_object* v_a_16_, lean_object* v_x_17_){
_start:
{
if (!lean_is_scalar(v_x_17_))
{
lean_object* v_key_19_; lean_object* v_tail_20_; size_t v___x_21_; size_t v___x_22_; uint8_t v___x_23_; 
v_key_19_ = lean_ctor_get(v_x_17_, 0);
v_tail_20_ = lean_ctor_get(v_x_17_, 2);
v___x_21_ = lean_ptr_addr(v_key_19_);
v___x_22_ = lean_ptr_addr(v_a_16_);
v___x_23_ = lean_usize_dec_eq(v___x_21_, v___x_22_);
if (v___x_23_ == 0)
{
v_x_17_ = v_tail_20_;
goto _start;
}
else
{
return v___x_23_;
}
}
else
{
uint8_t v___x_18_; 
v___x_18_ = 0;
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_25_, lean_object* v_x_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg(v_a_25_, v_x_26_);
lean_dec(v_x_26_);
lean_dec_ref(v_a_25_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg(lean_object* v_m_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_buckets_31_; lean_object* v___x_32_; size_t v___x_33_; size_t v___x_34_; size_t v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v___x_38_; uint64_t v_fold_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; size_t v___x_43_; size_t v___x_44_; size_t v___x_45_; size_t v___x_46_; size_t v___x_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v_buckets_31_ = lean_ctor_get(v_m_29_, 1);
v___x_32_ = lean_array_get_size(v_buckets_31_);
v___x_33_ = lean_ptr_addr(v_a_30_);
v___x_34_ = ((size_t)3ULL);
v___x_35_ = lean_usize_shift_right(v___x_33_, v___x_34_);
v___x_36_ = lean_usize_to_uint64(v___x_35_);
v___x_37_ = 32ULL;
v___x_38_ = lean_uint64_shift_right(v___x_36_, v___x_37_);
v_fold_39_ = lean_uint64_xor(v___x_36_, v___x_38_);
v___x_40_ = 16ULL;
v___x_41_ = lean_uint64_shift_right(v_fold_39_, v___x_40_);
v___x_42_ = lean_uint64_xor(v_fold_39_, v___x_41_);
v___x_43_ = lean_uint64_to_usize(v___x_42_);
v___x_44_ = lean_usize_of_nat(v___x_32_);
v___x_45_ = ((size_t)1ULL);
v___x_46_ = lean_usize_sub(v___x_44_, v___x_45_);
v___x_47_ = lean_usize_land(v___x_43_, v___x_46_);
v___x_48_ = lean_array_uget_borrowed(v_buckets_31_, v___x_47_);
v___x_49_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg(v_a_30_, v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg___boxed(lean_object* v_m_50_, lean_object* v_a_51_){
_start:
{
uint8_t v_res_52_; lean_object* v_r_53_; 
v_res_52_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg(v_m_50_, v_a_51_);
lean_dec_ref(v_a_51_);
lean_dec_ref(v_m_50_);
v_r_53_ = lean_box(v_res_52_);
return v_r_53_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg(lean_object* v_k_54_, lean_object* v_t_55_){
_start:
{
if (!lean_is_scalar(v_t_55_))
{
lean_object* v_k_56_; lean_object* v_l_57_; lean_object* v_r_58_; uint8_t v___x_59_; 
v_k_56_ = lean_ctor_get(v_t_55_, 1);
v_l_57_ = lean_ctor_get(v_t_55_, 3);
v_r_58_ = lean_ctor_get(v_t_55_, 4);
v___x_59_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_54_, v_k_56_);
switch(v___x_59_)
{
case 0:
{
v_t_55_ = v_l_57_;
goto _start;
}
case 1:
{
uint8_t v___x_61_; 
v___x_61_ = 1;
return v___x_61_;
}
case 2:
{
v_t_55_ = v_r_58_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_63_; 
v___x_63_ = 0;
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg___boxed(lean_object* v_k_64_, lean_object* v_t_65_){
_start:
{
uint8_t v_res_66_; lean_object* v_r_67_; 
v_res_66_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg(v_k_64_, v_t_65_);
lean_dec(v_t_65_);
lean_dec(v_k_64_);
v_r_67_ = lean_box(v_res_66_);
return v_r_67_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v_x_68_, lean_object* v_x_69_){
_start:
{
if (!lean_is_scalar(v_x_69_))
{
lean_object* v_key_70_; lean_object* v_value_71_; lean_object* v_tail_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_98_; 
v_key_70_ = lean_ctor_get(v_x_69_, 0);
v_value_71_ = lean_ctor_get(v_x_69_, 1);
v_tail_72_ = lean_ctor_get(v_x_69_, 2);
v_isSharedCheck_98_ = !lean_is_exclusive(v_x_69_);
if (v_isSharedCheck_98_ == 0)
{
v___x_74_ = v_x_69_;
v_isShared_75_ = v_isSharedCheck_98_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_tail_72_);
lean_inc(v_value_71_);
lean_inc(v_key_70_);
lean_dec(v_x_69_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_98_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; size_t v___x_77_; size_t v___x_78_; size_t v___x_79_; uint64_t v___x_80_; uint64_t v___x_81_; uint64_t v___x_82_; uint64_t v_fold_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; size_t v___x_87_; size_t v___x_88_; size_t v___x_89_; size_t v___x_90_; size_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
v___x_76_ = lean_array_get_size(v_x_68_);
v___x_77_ = lean_ptr_addr(v_key_70_);
v___x_78_ = ((size_t)3ULL);
v___x_79_ = lean_usize_shift_right(v___x_77_, v___x_78_);
v___x_80_ = lean_usize_to_uint64(v___x_79_);
v___x_81_ = 32ULL;
v___x_82_ = lean_uint64_shift_right(v___x_80_, v___x_81_);
v_fold_83_ = lean_uint64_xor(v___x_80_, v___x_82_);
v___x_84_ = 16ULL;
v___x_85_ = lean_uint64_shift_right(v_fold_83_, v___x_84_);
v___x_86_ = lean_uint64_xor(v_fold_83_, v___x_85_);
v___x_87_ = lean_uint64_to_usize(v___x_86_);
v___x_88_ = lean_usize_of_nat(v___x_76_);
v___x_89_ = ((size_t)1ULL);
v___x_90_ = lean_usize_sub(v___x_88_, v___x_89_);
v___x_91_ = lean_usize_land(v___x_87_, v___x_90_);
v___x_92_ = lean_array_uget_borrowed(v_x_68_, v___x_91_);
lean_inc(v___x_92_);
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 2, v___x_92_);
v___x_94_ = v___x_74_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v_key_70_);
lean_ctor_set(v_reuseFailAlloc_97_, 1, v_value_71_);
lean_ctor_set(v_reuseFailAlloc_97_, 2, v___x_92_);
v___x_94_ = v_reuseFailAlloc_97_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_95_; 
v___x_95_ = lean_array_uset(v_x_68_, v___x_91_, v___x_94_);
v_x_68_ = v___x_95_;
v_x_69_ = v_tail_72_;
goto _start;
}
}
}
else
{
return v_x_68_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4___redArg(lean_object* v_i_99_, lean_object* v_source_100_, lean_object* v_target_101_){
_start:
{
lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_102_ = lean_array_get_size(v_source_100_);
v___x_103_ = lean_nat_dec_lt(v_i_99_, v___x_102_);
if (v___x_103_ == 0)
{
lean_dec_ref(v_source_100_);
lean_dec(v_i_99_);
return v_target_101_;
}
else
{
lean_object* v_xs_104_; lean_object* v_es_105_; lean_object* v___x_106_; lean_object* v_source_107_; lean_object* v_target_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_xs_104_ = lean_ensure_exclusive_array(v_source_100_);
v_es_105_ = lean_array_fget_borrowed(v_xs_104_, v_i_99_);
v___x_106_ = lean_box(0);
v_source_107_ = lean_array_fset_exclusive_no_dec(v_xs_104_, v_i_99_, v___x_106_);
v_target_108_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(v_target_101_, v_es_105_);
v___x_109_ = lean_unsigned_to_nat(1u);
v___x_110_ = lean_nat_add(v_i_99_, v___x_109_);
lean_dec(v_i_99_);
v_i_99_ = v___x_110_;
v_source_100_ = v_source_107_;
v_target_101_ = v_target_108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2___redArg(lean_object* v_data_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v_nbuckets_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_113_ = lean_array_get_size(v_data_112_);
v___x_114_ = lean_unsigned_to_nat(2u);
v_nbuckets_115_ = lean_nat_mul(v___x_113_, v___x_114_);
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = lean_box(0);
v___x_118_ = lean_mk_array(v_nbuckets_115_, v___x_117_);
v___x_119_ = lean_array_propagate_mark(v_data_112_, v___x_118_);
v___x_120_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4___redArg(v___x_116_, v_data_112_, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1___redArg(lean_object* v_m_121_, lean_object* v_a_122_, lean_object* v_b_123_){
_start:
{
lean_object* v_size_124_; lean_object* v_buckets_125_; lean_object* v___x_126_; size_t v___x_127_; size_t v___x_128_; size_t v___x_129_; uint64_t v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v_fold_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; size_t v___x_137_; size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; lean_object* v_bkt_142_; uint8_t v___x_143_; 
v_size_124_ = lean_ctor_get(v_m_121_, 0);
v_buckets_125_ = lean_ctor_get(v_m_121_, 1);
v___x_126_ = lean_array_get_size(v_buckets_125_);
v___x_127_ = lean_ptr_addr(v_a_122_);
v___x_128_ = ((size_t)3ULL);
v___x_129_ = lean_usize_shift_right(v___x_127_, v___x_128_);
v___x_130_ = lean_usize_to_uint64(v___x_129_);
v___x_131_ = 32ULL;
v___x_132_ = lean_uint64_shift_right(v___x_130_, v___x_131_);
v_fold_133_ = lean_uint64_xor(v___x_130_, v___x_132_);
v___x_134_ = 16ULL;
v___x_135_ = lean_uint64_shift_right(v_fold_133_, v___x_134_);
v___x_136_ = lean_uint64_xor(v_fold_133_, v___x_135_);
v___x_137_ = lean_uint64_to_usize(v___x_136_);
v___x_138_ = lean_usize_of_nat(v___x_126_);
v___x_139_ = ((size_t)1ULL);
v___x_140_ = lean_usize_sub(v___x_138_, v___x_139_);
v___x_141_ = lean_usize_land(v___x_137_, v___x_140_);
v_bkt_142_ = lean_array_uget_borrowed(v_buckets_125_, v___x_141_);
v___x_143_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg(v_a_122_, v_bkt_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_164_; 
lean_inc_ref(v_buckets_125_);
lean_inc(v_size_124_);
v_isSharedCheck_164_ = !lean_is_exclusive(v_m_121_);
if (v_isSharedCheck_164_ == 0)
{
lean_object* v_unused_165_; lean_object* v_unused_166_; 
v_unused_165_ = lean_ctor_get(v_m_121_, 1);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_m_121_, 0);
lean_dec(v_unused_166_);
v___x_145_ = v_m_121_;
v_isShared_146_ = v_isSharedCheck_164_;
goto v_resetjp_144_;
}
else
{
lean_dec(v_m_121_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_164_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___x_147_; lean_object* v_size_x27_148_; lean_object* v___x_149_; lean_object* v_buckets_x27_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; 
v___x_147_ = lean_unsigned_to_nat(1u);
v_size_x27_148_ = lean_nat_add(v_size_124_, v___x_147_);
lean_dec(v_size_124_);
lean_inc(v_bkt_142_);
v___x_149_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_149_, 0, v_a_122_);
lean_ctor_set(v___x_149_, 1, v_b_123_);
lean_ctor_set(v___x_149_, 2, v_bkt_142_);
v_buckets_x27_150_ = lean_array_uset(v_buckets_125_, v___x_141_, v___x_149_);
v___x_151_ = lean_unsigned_to_nat(4u);
v___x_152_ = lean_nat_mul(v_size_x27_148_, v___x_151_);
v___x_153_ = lean_unsigned_to_nat(3u);
v___x_154_ = lean_nat_div(v___x_152_, v___x_153_);
lean_dec(v___x_152_);
v___x_155_ = lean_array_get_size(v_buckets_x27_150_);
v___x_156_ = lean_nat_dec_le(v___x_154_, v___x_155_);
lean_dec(v___x_154_);
if (v___x_156_ == 0)
{
lean_object* v_val_157_; lean_object* v___x_159_; 
v_val_157_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2___redArg(v_buckets_x27_150_);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 1, v_val_157_);
lean_ctor_set(v___x_145_, 0, v_size_x27_148_);
v___x_159_ = v___x_145_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_size_x27_148_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_val_157_);
v___x_159_ = v_reuseFailAlloc_160_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
return v___x_159_;
}
}
else
{
lean_object* v___x_162_; 
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 1, v_buckets_x27_150_);
lean_ctor_set(v___x_145_, 0, v_size_x27_148_);
v___x_162_ = v___x_145_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_size_x27_148_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_buckets_x27_150_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
}
else
{
lean_dec(v_b_123_);
lean_dec_ref(v_a_122_);
return v_m_121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectMVars_main(lean_object* v_x_167_, lean_object* v_a_168_){
_start:
{
lean_object* v_d_170_; lean_object* v_b_171_; lean_object* v___y_172_; 
switch(lean_ptr_tag(v_x_167_))
{
case 11:
{
lean_object* v_struct_175_; lean_object* v___x_176_; 
v_struct_175_ = lean_ctor_get(v_x_167_, 2);
lean_inc_ref(v_struct_175_);
lean_dec_ref_known(v_x_167_, 3);
v___x_176_ = l_Lean_CollectMVars_visit(v_struct_175_, v_a_168_);
return v___x_176_;
}
case 7:
{
lean_object* v_binderType_177_; lean_object* v_body_178_; 
v_binderType_177_ = lean_ctor_get(v_x_167_, 1);
lean_inc_ref(v_binderType_177_);
v_body_178_ = lean_ctor_get(v_x_167_, 2);
lean_inc_ref(v_body_178_);
lean_dec_ref_known(v_x_167_, 3);
v_d_170_ = v_binderType_177_;
v_b_171_ = v_body_178_;
v___y_172_ = v_a_168_;
goto v___jp_169_;
}
case 6:
{
lean_object* v_binderType_179_; lean_object* v_body_180_; 
v_binderType_179_ = lean_ctor_get(v_x_167_, 1);
lean_inc_ref(v_binderType_179_);
v_body_180_ = lean_ctor_get(v_x_167_, 2);
lean_inc_ref(v_body_180_);
lean_dec_ref_known(v_x_167_, 3);
v_d_170_ = v_binderType_179_;
v_b_171_ = v_body_180_;
v___y_172_ = v_a_168_;
goto v___jp_169_;
}
case 8:
{
lean_object* v_type_181_; lean_object* v_value_182_; lean_object* v_body_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_type_181_ = lean_ctor_get(v_x_167_, 1);
lean_inc_ref(v_type_181_);
v_value_182_ = lean_ctor_get(v_x_167_, 2);
lean_inc_ref(v_value_182_);
v_body_183_ = lean_ctor_get(v_x_167_, 3);
lean_inc_ref(v_body_183_);
lean_dec_ref_known(v_x_167_, 4);
v___x_184_ = l_Lean_CollectMVars_visit(v_type_181_, v_a_168_);
v___x_185_ = l_Lean_CollectMVars_visit(v_value_182_, v___x_184_);
v___x_186_ = l_Lean_CollectMVars_visit(v_body_183_, v___x_185_);
return v___x_186_;
}
case 5:
{
lean_object* v_fn_187_; lean_object* v_arg_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v_fn_187_ = lean_ctor_get(v_x_167_, 0);
lean_inc_ref(v_fn_187_);
v_arg_188_ = lean_ctor_get(v_x_167_, 1);
lean_inc_ref(v_arg_188_);
lean_dec_ref_known(v_x_167_, 2);
v___x_189_ = l_Lean_CollectMVars_visit(v_fn_187_, v_a_168_);
v___x_190_ = l_Lean_CollectMVars_visit(v_arg_188_, v___x_189_);
return v___x_190_;
}
case 10:
{
lean_object* v_expr_191_; lean_object* v___x_192_; 
v_expr_191_ = lean_ctor_get(v_x_167_, 1);
lean_inc_ref(v_expr_191_);
lean_dec_ref_known(v_x_167_, 2);
v___x_192_ = l_Lean_CollectMVars_visit(v_expr_191_, v_a_168_);
return v___x_192_;
}
case 2:
{
lean_object* v_mvarId_193_; lean_object* v_visited_194_; lean_object* v_mvarSet_195_; lean_object* v_result_196_; uint8_t v___x_197_; 
v_mvarId_193_ = lean_ctor_get(v_x_167_, 0);
lean_inc(v_mvarId_193_);
lean_dec_ref_known(v_x_167_, 1);
v_visited_194_ = lean_ctor_get(v_a_168_, 0);
v_mvarSet_195_ = lean_ctor_get(v_a_168_, 1);
v_result_196_ = lean_ctor_get(v_a_168_, 2);
v___x_197_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg(v_mvarId_193_, v_mvarSet_195_);
if (v___x_197_ == 0)
{
lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_206_; 
lean_inc_ref(v_result_196_);
lean_inc(v_mvarSet_195_);
lean_inc_ref(v_visited_194_);
v_isSharedCheck_206_ = !lean_is_exclusive(v_a_168_);
if (v_isSharedCheck_206_ == 0)
{
lean_object* v_unused_207_; lean_object* v_unused_208_; lean_object* v_unused_209_; 
v_unused_207_ = lean_ctor_get(v_a_168_, 2);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_a_168_, 1);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_a_168_, 0);
lean_dec(v_unused_209_);
v___x_199_ = v_a_168_;
v_isShared_200_ = v_isSharedCheck_206_;
goto v_resetjp_198_;
}
else
{
lean_dec(v_a_168_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_206_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_204_; 
lean_inc(v_mvarId_193_);
v___x_201_ = l_Lean_MVarIdSet_insert(v_mvarSet_195_, v_mvarId_193_);
v___x_202_ = lean_array_push(v_result_196_, v_mvarId_193_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 2, v___x_202_);
lean_ctor_set(v___x_199_, 1, v___x_201_);
v___x_204_ = v___x_199_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_visited_194_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_205_, 2, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
else
{
lean_dec(v_mvarId_193_);
return v_a_168_;
}
}
default: 
{
lean_dec_ref(v_x_167_);
return v_a_168_;
}
}
v___jp_169_:
{
lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_173_ = l_Lean_CollectMVars_visit(v_d_170_, v___y_172_);
v___x_174_ = l_Lean_CollectMVars_visit(v_b_171_, v___x_173_);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectMVars_visit(lean_object* v_e_210_, lean_object* v_s_211_){
_start:
{
uint8_t v___x_212_; 
v___x_212_ = l_Lean_Expr_hasExprMVar(v_e_210_);
if (v___x_212_ == 0)
{
lean_dec_ref(v_e_210_);
return v_s_211_;
}
else
{
uint8_t v___x_213_; 
v___x_213_ = l_Lean_Expr_isMVar(v_e_210_);
if (v___x_213_ == 0)
{
lean_object* v_visited_214_; lean_object* v_mvarSet_215_; lean_object* v_result_216_; uint8_t v___x_217_; 
v_visited_214_ = lean_ctor_get(v_s_211_, 0);
v_mvarSet_215_ = lean_ctor_get(v_s_211_, 1);
v_result_216_ = lean_ctor_get(v_s_211_, 2);
v___x_217_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg(v_visited_214_, v_e_210_);
if (v___x_217_ == 0)
{
lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_227_; 
lean_inc_ref(v_result_216_);
lean_inc(v_mvarSet_215_);
lean_inc_ref(v_visited_214_);
v_isSharedCheck_227_ = !lean_is_exclusive(v_s_211_);
if (v_isSharedCheck_227_ == 0)
{
lean_object* v_unused_228_; lean_object* v_unused_229_; lean_object* v_unused_230_; 
v_unused_228_ = lean_ctor_get(v_s_211_, 2);
lean_dec(v_unused_228_);
v_unused_229_ = lean_ctor_get(v_s_211_, 1);
lean_dec(v_unused_229_);
v_unused_230_ = lean_ctor_get(v_s_211_, 0);
lean_dec(v_unused_230_);
v___x_219_ = v_s_211_;
v_isShared_220_ = v_isSharedCheck_227_;
goto v_resetjp_218_;
}
else
{
lean_dec(v_s_211_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_227_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_224_; 
v___x_221_ = lean_box(0);
lean_inc_ref(v_e_210_);
v___x_222_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1___redArg(v_visited_214_, v_e_210_, v___x_221_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 0, v___x_222_);
v___x_224_ = v___x_219_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_mvarSet_215_);
lean_ctor_set(v_reuseFailAlloc_226_, 2, v_result_216_);
v___x_224_ = v_reuseFailAlloc_226_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_225_; 
v___x_225_ = l_Lean_CollectMVars_main(v_e_210_, v___x_224_);
return v___x_225_;
}
}
}
else
{
lean_dec_ref(v_e_210_);
return v_s_211_;
}
}
else
{
lean_object* v___x_231_; 
v___x_231_ = l_Lean_CollectMVars_main(v_e_210_, v_s_211_);
return v___x_231_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0(lean_object* v_00_u03b2_232_, lean_object* v_m_233_, lean_object* v_a_234_){
_start:
{
uint8_t v___x_235_; 
v___x_235_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___redArg(v_m_233_, v_a_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0___boxed(lean_object* v_00_u03b2_236_, lean_object* v_m_237_, lean_object* v_a_238_){
_start:
{
uint8_t v_res_239_; lean_object* v_r_240_; 
v_res_239_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0(v_00_u03b2_236_, v_m_237_, v_a_238_);
lean_dec_ref(v_a_238_);
lean_dec_ref(v_m_237_);
v_r_240_ = lean_box(v_res_239_);
return v_r_240_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1(lean_object* v_00_u03b2_241_, lean_object* v_m_242_, lean_object* v_a_243_, lean_object* v_b_244_){
_start:
{
lean_object* v___x_245_; 
v___x_245_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1___redArg(v_m_242_, v_a_243_, v_b_244_);
return v___x_245_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3(lean_object* v_00_u03b2_246_, lean_object* v_k_247_, lean_object* v_t_248_){
_start:
{
uint8_t v___x_249_; 
v___x_249_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___redArg(v_k_247_, v_t_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3___boxed(lean_object* v_00_u03b2_250_, lean_object* v_k_251_, lean_object* v_t_252_){
_start:
{
uint8_t v_res_253_; lean_object* v_r_254_; 
v_res_253_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectMVars_main_spec__3(v_00_u03b2_250_, v_k_251_, v_t_252_);
lean_dec(v_t_252_);
lean_dec(v_k_251_);
v_r_254_ = lean_box(v_res_253_);
return v_r_254_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0(lean_object* v_00_u03b2_255_, lean_object* v_a_256_, lean_object* v_x_257_){
_start:
{
uint8_t v___x_258_; 
v___x_258_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___redArg(v_a_256_, v_x_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_259_, lean_object* v_a_260_, lean_object* v_x_261_){
_start:
{
uint8_t v_res_262_; lean_object* v_r_263_; 
v_res_262_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectMVars_visit_spec__0_spec__0(v_00_u03b2_259_, v_a_260_, v_x_261_);
lean_dec(v_x_261_);
lean_dec_ref(v_a_260_);
v_r_263_ = lean_box(v_res_262_);
return v_r_263_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2(lean_object* v_00_u03b2_264_, lean_object* v_data_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2___redArg(v_data_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_267_, lean_object* v_i_268_, lean_object* v_source_269_, lean_object* v_target_270_){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4___redArg(v_i_268_, v_source_269_, v_target_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_272_, lean_object* v_x_273_, lean_object* v_x_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectMVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(v_x_273_, v_x_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_collectMVars(lean_object* v_s_276_, lean_object* v_e_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = l_Lean_CollectMVars_visit(v_e_277_, v_s_276_);
return v___x_278_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_CollectMVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_CollectMVars_State_empty = _init_l_Lean_CollectMVars_State_empty();
lean_mark_persistent(l_Lean_CollectMVars_State_empty);
l_Lean_CollectMVars_instEmptyCollectionState = _init_l_Lean_CollectMVars_instEmptyCollectionState();
lean_mark_persistent(l_Lean_CollectMVars_instEmptyCollectionState);
l_Lean_CollectMVars_instInhabitedState = _init_l_Lean_CollectMVars_instInhabitedState();
lean_mark_persistent(l_Lean_CollectMVars_instInhabitedState);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_CollectMVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_CollectMVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_CollectMVars(builtin);
}
#ifdef __cplusplus
}
#endif
