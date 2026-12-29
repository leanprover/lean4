// Lean compiler output
// Module: Lean.Util.CollectFVars
// Imports: public import Lean.LocalContext public import Lean.Meta.Sym.ExprPtr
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
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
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
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_CollectFVars_State_ofFVarSet___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectFVars_State_ofFVarSet___closed__0;
static lean_once_cell_t l_Lean_CollectFVars_State_ofFVarSet___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectFVars_State_ofFVarSet___closed__1;
LEAN_EXPORT lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
static const lean_array_object l_Lean_CollectFVars_instEmptyCollectionState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_CollectFVars_instEmptyCollectionState___closed__0 = (const lean_object*)&l_Lean_CollectFVars_instEmptyCollectionState___closed__0_value;
static lean_once_cell_t l_Lean_CollectFVars_instEmptyCollectionState___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_CollectFVars_instEmptyCollectionState___closed__1;
LEAN_EXPORT lean_object* l_Lean_CollectFVars_instEmptyCollectionState;
LEAN_EXPORT lean_object* l_Lean_CollectFVars_instInhabitedState;
LEAN_EXPORT lean_object* l_Lean_CollectFVars_State_add(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectFVars_main(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectFVars_visit(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
static lean_object* _init_l_Lean_CollectFVars_State_ofFVarSet___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_CollectFVars_State_ofFVarSet___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_CollectFVars_State_ofFVarSet___closed__0, &l_Lean_CollectFVars_State_ofFVarSet___closed__0_once, _init_l_Lean_CollectFVars_State_ofFVarSet___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object* v_fvarSet_7_, lean_object* v_fvarIds_8_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_obj_once(&l_Lean_CollectFVars_State_ofFVarSet___closed__1, &l_Lean_CollectFVars_State_ofFVarSet___closed__1_once, _init_l_Lean_CollectFVars_State_ofFVarSet___closed__1);
v___x_10_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v_fvarSet_7_);
lean_ctor_set(v___x_10_, 2, v_fvarIds_8_);
return v___x_10_;
}
}
static lean_object* _init_l_Lean_CollectFVars_instEmptyCollectionState___closed__1(void){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_13_ = ((lean_object*)(l_Lean_CollectFVars_instEmptyCollectionState___closed__0));
v___x_14_ = lean_box(1);
v___x_15_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_14_, v___x_13_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_CollectFVars_instEmptyCollectionState(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_CollectFVars_instEmptyCollectionState___closed__1, &l_Lean_CollectFVars_instEmptyCollectionState___closed__1_once, _init_l_Lean_CollectFVars_instEmptyCollectionState___closed__1);
return v___x_16_;
}
}
static lean_object* _init_l_Lean_CollectFVars_instInhabitedState(void){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = lean_obj_once(&l_Lean_CollectFVars_instEmptyCollectionState___closed__1, &l_Lean_CollectFVars_instEmptyCollectionState___closed__1_once, _init_l_Lean_CollectFVars_instEmptyCollectionState___closed__1);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectFVars_State_add(lean_object* v_s_18_, lean_object* v_fvarId_19_){
_start:
{
lean_object* v_visited_20_; lean_object* v_fvarSet_21_; lean_object* v_fvarIds_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_31_; 
v_visited_20_ = lean_ctor_get(v_s_18_, 0);
v_fvarSet_21_ = lean_ctor_get(v_s_18_, 1);
v_fvarIds_22_ = lean_ctor_get(v_s_18_, 2);
v_isSharedCheck_31_ = !lean_is_exclusive(v_s_18_);
if (v_isSharedCheck_31_ == 0)
{
v___x_24_ = v_s_18_;
v_isShared_25_ = v_isSharedCheck_31_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_fvarIds_22_);
lean_inc(v_fvarSet_21_);
lean_inc(v_visited_20_);
lean_dec(v_s_18_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_31_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_29_; 
lean_inc(v_fvarId_19_);
v___x_26_ = l_Lean_FVarIdSet_insert(v_fvarSet_21_, v_fvarId_19_);
v___x_27_ = lean_array_push(v_fvarIds_22_, v_fvarId_19_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 2, v___x_27_);
lean_ctor_set(v___x_24_, 1, v___x_26_);
v___x_29_ = v___x_24_;
goto v_reusejp_28_;
}
else
{
lean_object* v_reuseFailAlloc_30_; 
v_reuseFailAlloc_30_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_30_, 0, v_visited_20_);
lean_ctor_set(v_reuseFailAlloc_30_, 1, v___x_26_);
lean_ctor_set(v_reuseFailAlloc_30_, 2, v___x_27_);
v___x_29_ = v_reuseFailAlloc_30_;
goto v_reusejp_28_;
}
v_reusejp_28_:
{
return v___x_29_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg(lean_object* v_k_32_, lean_object* v_t_33_){
_start:
{
if (!lean_is_scalar(v_t_33_))
{
lean_object* v_k_34_; lean_object* v_l_35_; lean_object* v_r_36_; uint8_t v___x_37_; 
v_k_34_ = lean_ctor_get(v_t_33_, 1);
v_l_35_ = lean_ctor_get(v_t_33_, 3);
v_r_36_ = lean_ctor_get(v_t_33_, 4);
v___x_37_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_32_, v_k_34_);
switch(v___x_37_)
{
case 0:
{
v_t_33_ = v_l_35_;
goto _start;
}
case 1:
{
uint8_t v___x_39_; 
v___x_39_ = 1;
return v___x_39_;
}
case 2:
{
v_t_33_ = v_r_36_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_41_; 
v___x_41_ = 0;
return v___x_41_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg___boxed(lean_object* v_k_42_, lean_object* v_t_43_){
_start:
{
uint8_t v_res_44_; lean_object* v_r_45_; 
v_res_44_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg(v_k_42_, v_t_43_);
lean_dec(v_t_43_);
lean_dec(v_k_42_);
v_r_45_ = lean_box(v_res_44_);
return v_r_45_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v_x_46_, lean_object* v_x_47_){
_start:
{
if (!lean_is_scalar(v_x_47_))
{
lean_object* v_key_48_; lean_object* v_value_49_; lean_object* v_tail_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_76_; 
v_key_48_ = lean_ctor_get(v_x_47_, 0);
v_value_49_ = lean_ctor_get(v_x_47_, 1);
v_tail_50_ = lean_ctor_get(v_x_47_, 2);
v_isSharedCheck_76_ = !lean_is_exclusive(v_x_47_);
if (v_isSharedCheck_76_ == 0)
{
v___x_52_ = v_x_47_;
v_isShared_53_ = v_isSharedCheck_76_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_tail_50_);
lean_inc(v_value_49_);
lean_inc(v_key_48_);
lean_dec(v_x_47_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_76_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_54_; size_t v___x_55_; size_t v___x_56_; size_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v___x_60_; uint64_t v_fold_61_; uint64_t v___x_62_; uint64_t v___x_63_; uint64_t v___x_64_; size_t v___x_65_; size_t v___x_66_; size_t v___x_67_; size_t v___x_68_; size_t v___x_69_; lean_object* v___x_70_; lean_object* v___x_72_; 
v___x_54_ = lean_array_get_size(v_x_46_);
v___x_55_ = lean_ptr_addr(v_key_48_);
v___x_56_ = ((size_t)3ULL);
v___x_57_ = lean_usize_shift_right(v___x_55_, v___x_56_);
v___x_58_ = lean_usize_to_uint64(v___x_57_);
v___x_59_ = 32ULL;
v___x_60_ = lean_uint64_shift_right(v___x_58_, v___x_59_);
v_fold_61_ = lean_uint64_xor(v___x_58_, v___x_60_);
v___x_62_ = 16ULL;
v___x_63_ = lean_uint64_shift_right(v_fold_61_, v___x_62_);
v___x_64_ = lean_uint64_xor(v_fold_61_, v___x_63_);
v___x_65_ = lean_uint64_to_usize(v___x_64_);
v___x_66_ = lean_usize_of_nat(v___x_54_);
v___x_67_ = ((size_t)1ULL);
v___x_68_ = lean_usize_sub(v___x_66_, v___x_67_);
v___x_69_ = lean_usize_land(v___x_65_, v___x_68_);
v___x_70_ = lean_array_uget_borrowed(v_x_46_, v___x_69_);
lean_inc(v___x_70_);
if (v_isShared_53_ == 0)
{
lean_ctor_set(v___x_52_, 2, v___x_70_);
v___x_72_ = v___x_52_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v_key_48_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v_value_49_);
lean_ctor_set(v_reuseFailAlloc_75_, 2, v___x_70_);
v___x_72_ = v_reuseFailAlloc_75_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_object* v___x_73_; 
v___x_73_ = lean_array_uset(v_x_46_, v___x_69_, v___x_72_);
v_x_46_ = v___x_73_;
v_x_47_ = v_tail_50_;
goto _start;
}
}
}
else
{
return v_x_46_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4___redArg(lean_object* v_i_77_, lean_object* v_source_78_, lean_object* v_target_79_){
_start:
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = lean_array_get_size(v_source_78_);
v___x_81_ = lean_nat_dec_lt(v_i_77_, v___x_80_);
if (v___x_81_ == 0)
{
lean_dec_ref(v_source_78_);
lean_dec(v_i_77_);
return v_target_79_;
}
else
{
lean_object* v_xs_82_; lean_object* v_es_83_; lean_object* v___x_84_; lean_object* v_source_85_; lean_object* v_target_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v_xs_82_ = lean_ensure_exclusive_array(v_source_78_);
v_es_83_ = lean_array_fget_borrowed(v_xs_82_, v_i_77_);
v___x_84_ = lean_box(0);
v_source_85_ = lean_array_fset_exclusive_no_dec(v_xs_82_, v_i_77_, v___x_84_);
v_target_86_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(v_target_79_, v_es_83_);
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_add(v_i_77_, v___x_87_);
lean_dec(v_i_77_);
v_i_77_ = v___x_88_;
v_source_78_ = v_source_85_;
v_target_79_ = v_target_86_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2___redArg(lean_object* v_data_90_){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v_nbuckets_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_91_ = lean_array_get_size(v_data_90_);
v___x_92_ = lean_unsigned_to_nat(2u);
v_nbuckets_93_ = lean_nat_mul(v___x_91_, v___x_92_);
v___x_94_ = lean_unsigned_to_nat(0u);
v___x_95_ = lean_box(0);
v___x_96_ = lean_mk_array(v_nbuckets_93_, v___x_95_);
v___x_97_ = lean_array_propagate_mark(v_data_90_, v___x_96_);
v___x_98_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4___redArg(v___x_94_, v_data_90_, v___x_97_);
return v___x_98_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg(lean_object* v_a_99_, lean_object* v_x_100_){
_start:
{
if (!lean_is_scalar(v_x_100_))
{
lean_object* v_key_102_; lean_object* v_tail_103_; size_t v___x_104_; size_t v___x_105_; uint8_t v___x_106_; 
v_key_102_ = lean_ctor_get(v_x_100_, 0);
v_tail_103_ = lean_ctor_get(v_x_100_, 2);
v___x_104_ = lean_ptr_addr(v_key_102_);
v___x_105_ = lean_ptr_addr(v_a_99_);
v___x_106_ = lean_usize_dec_eq(v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
v_x_100_ = v_tail_103_;
goto _start;
}
else
{
return v___x_106_;
}
}
else
{
uint8_t v___x_101_; 
v___x_101_ = 0;
return v___x_101_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg___boxed(lean_object* v_a_108_, lean_object* v_x_109_){
_start:
{
uint8_t v_res_110_; lean_object* v_r_111_; 
v_res_110_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg(v_a_108_, v_x_109_);
lean_dec(v_x_109_);
lean_dec_ref(v_a_108_);
v_r_111_ = lean_box(v_res_110_);
return v_r_111_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1___redArg(lean_object* v_m_112_, lean_object* v_a_113_, lean_object* v_b_114_){
_start:
{
lean_object* v_size_115_; lean_object* v_buckets_116_; lean_object* v___x_117_; size_t v___x_118_; size_t v___x_119_; size_t v___x_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v_fold_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; lean_object* v_bkt_133_; uint8_t v___x_134_; 
v_size_115_ = lean_ctor_get(v_m_112_, 0);
v_buckets_116_ = lean_ctor_get(v_m_112_, 1);
v___x_117_ = lean_array_get_size(v_buckets_116_);
v___x_118_ = lean_ptr_addr(v_a_113_);
v___x_119_ = ((size_t)3ULL);
v___x_120_ = lean_usize_shift_right(v___x_118_, v___x_119_);
v___x_121_ = lean_usize_to_uint64(v___x_120_);
v___x_122_ = 32ULL;
v___x_123_ = lean_uint64_shift_right(v___x_121_, v___x_122_);
v_fold_124_ = lean_uint64_xor(v___x_121_, v___x_123_);
v___x_125_ = 16ULL;
v___x_126_ = lean_uint64_shift_right(v_fold_124_, v___x_125_);
v___x_127_ = lean_uint64_xor(v_fold_124_, v___x_126_);
v___x_128_ = lean_uint64_to_usize(v___x_127_);
v___x_129_ = lean_usize_of_nat(v___x_117_);
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_sub(v___x_129_, v___x_130_);
v___x_132_ = lean_usize_land(v___x_128_, v___x_131_);
v_bkt_133_ = lean_array_uget_borrowed(v_buckets_116_, v___x_132_);
v___x_134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg(v_a_113_, v_bkt_133_);
if (v___x_134_ == 0)
{
lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_155_; 
lean_inc_ref(v_buckets_116_);
lean_inc(v_size_115_);
v_isSharedCheck_155_ = !lean_is_exclusive(v_m_112_);
if (v_isSharedCheck_155_ == 0)
{
lean_object* v_unused_156_; lean_object* v_unused_157_; 
v_unused_156_ = lean_ctor_get(v_m_112_, 1);
lean_dec(v_unused_156_);
v_unused_157_ = lean_ctor_get(v_m_112_, 0);
lean_dec(v_unused_157_);
v___x_136_ = v_m_112_;
v_isShared_137_ = v_isSharedCheck_155_;
goto v_resetjp_135_;
}
else
{
lean_dec(v_m_112_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_155_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_138_; lean_object* v_size_x27_139_; lean_object* v___x_140_; lean_object* v_buckets_x27_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_138_ = lean_unsigned_to_nat(1u);
v_size_x27_139_ = lean_nat_add(v_size_115_, v___x_138_);
lean_dec(v_size_115_);
lean_inc(v_bkt_133_);
v___x_140_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_140_, 0, v_a_113_);
lean_ctor_set(v___x_140_, 1, v_b_114_);
lean_ctor_set(v___x_140_, 2, v_bkt_133_);
v_buckets_x27_141_ = lean_array_uset(v_buckets_116_, v___x_132_, v___x_140_);
v___x_142_ = lean_unsigned_to_nat(4u);
v___x_143_ = lean_nat_mul(v_size_x27_139_, v___x_142_);
v___x_144_ = lean_unsigned_to_nat(3u);
v___x_145_ = lean_nat_div(v___x_143_, v___x_144_);
lean_dec(v___x_143_);
v___x_146_ = lean_array_get_size(v_buckets_x27_141_);
v___x_147_ = lean_nat_dec_le(v___x_145_, v___x_146_);
lean_dec(v___x_145_);
if (v___x_147_ == 0)
{
lean_object* v_val_148_; lean_object* v___x_150_; 
v_val_148_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2___redArg(v_buckets_x27_141_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v_val_148_);
lean_ctor_set(v___x_136_, 0, v_size_x27_139_);
v___x_150_ = v___x_136_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_size_x27_139_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_val_148_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
else
{
lean_object* v___x_153_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v_buckets_x27_141_);
lean_ctor_set(v___x_136_, 0, v_size_x27_139_);
v___x_153_ = v___x_136_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_size_x27_139_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_buckets_x27_141_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
else
{
lean_dec(v_b_114_);
lean_dec_ref(v_a_113_);
return v_m_112_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg(lean_object* v_m_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_buckets_160_; lean_object* v___x_161_; size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; uint64_t v___x_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v_fold_168_; uint64_t v___x_169_; uint64_t v___x_170_; uint64_t v___x_171_; size_t v___x_172_; size_t v___x_173_; size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; 
v_buckets_160_ = lean_ctor_get(v_m_158_, 1);
v___x_161_ = lean_array_get_size(v_buckets_160_);
v___x_162_ = lean_ptr_addr(v_a_159_);
v___x_163_ = ((size_t)3ULL);
v___x_164_ = lean_usize_shift_right(v___x_162_, v___x_163_);
v___x_165_ = lean_usize_to_uint64(v___x_164_);
v___x_166_ = 32ULL;
v___x_167_ = lean_uint64_shift_right(v___x_165_, v___x_166_);
v_fold_168_ = lean_uint64_xor(v___x_165_, v___x_167_);
v___x_169_ = 16ULL;
v___x_170_ = lean_uint64_shift_right(v_fold_168_, v___x_169_);
v___x_171_ = lean_uint64_xor(v_fold_168_, v___x_170_);
v___x_172_ = lean_uint64_to_usize(v___x_171_);
v___x_173_ = lean_usize_of_nat(v___x_161_);
v___x_174_ = ((size_t)1ULL);
v___x_175_ = lean_usize_sub(v___x_173_, v___x_174_);
v___x_176_ = lean_usize_land(v___x_172_, v___x_175_);
v___x_177_ = lean_array_uget_borrowed(v_buckets_160_, v___x_176_);
v___x_178_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg(v_a_159_, v___x_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg___boxed(lean_object* v_m_179_, lean_object* v_a_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg(v_m_179_, v_a_180_);
lean_dec_ref(v_a_180_);
lean_dec_ref(v_m_179_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectFVars_main(lean_object* v_x_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_d_186_; lean_object* v_b_187_; lean_object* v___y_188_; 
switch(lean_ptr_tag(v_x_183_))
{
case 11:
{
lean_object* v_struct_191_; lean_object* v___x_192_; 
v_struct_191_ = lean_ctor_get(v_x_183_, 2);
lean_inc_ref(v_struct_191_);
lean_dec_ref_known(v_x_183_, 3);
v___x_192_ = l_Lean_CollectFVars_visit(v_struct_191_, v_a_184_);
return v___x_192_;
}
case 7:
{
lean_object* v_binderType_193_; lean_object* v_body_194_; 
v_binderType_193_ = lean_ctor_get(v_x_183_, 1);
lean_inc_ref(v_binderType_193_);
v_body_194_ = lean_ctor_get(v_x_183_, 2);
lean_inc_ref(v_body_194_);
lean_dec_ref_known(v_x_183_, 3);
v_d_186_ = v_binderType_193_;
v_b_187_ = v_body_194_;
v___y_188_ = v_a_184_;
goto v___jp_185_;
}
case 6:
{
lean_object* v_binderType_195_; lean_object* v_body_196_; 
v_binderType_195_ = lean_ctor_get(v_x_183_, 1);
lean_inc_ref(v_binderType_195_);
v_body_196_ = lean_ctor_get(v_x_183_, 2);
lean_inc_ref(v_body_196_);
lean_dec_ref_known(v_x_183_, 3);
v_d_186_ = v_binderType_195_;
v_b_187_ = v_body_196_;
v___y_188_ = v_a_184_;
goto v___jp_185_;
}
case 8:
{
lean_object* v_type_197_; lean_object* v_value_198_; lean_object* v_body_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_type_197_ = lean_ctor_get(v_x_183_, 1);
lean_inc_ref(v_type_197_);
v_value_198_ = lean_ctor_get(v_x_183_, 2);
lean_inc_ref(v_value_198_);
v_body_199_ = lean_ctor_get(v_x_183_, 3);
lean_inc_ref(v_body_199_);
lean_dec_ref_known(v_x_183_, 4);
v___x_200_ = l_Lean_CollectFVars_visit(v_type_197_, v_a_184_);
v___x_201_ = l_Lean_CollectFVars_visit(v_value_198_, v___x_200_);
v___x_202_ = l_Lean_CollectFVars_visit(v_body_199_, v___x_201_);
return v___x_202_;
}
case 5:
{
lean_object* v_fn_203_; lean_object* v_arg_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v_fn_203_ = lean_ctor_get(v_x_183_, 0);
lean_inc_ref(v_fn_203_);
v_arg_204_ = lean_ctor_get(v_x_183_, 1);
lean_inc_ref(v_arg_204_);
lean_dec_ref_known(v_x_183_, 2);
v___x_205_ = l_Lean_CollectFVars_visit(v_fn_203_, v_a_184_);
v___x_206_ = l_Lean_CollectFVars_visit(v_arg_204_, v___x_205_);
return v___x_206_;
}
case 10:
{
lean_object* v_expr_207_; lean_object* v___x_208_; 
v_expr_207_ = lean_ctor_get(v_x_183_, 1);
lean_inc_ref(v_expr_207_);
lean_dec_ref_known(v_x_183_, 2);
v___x_208_ = l_Lean_CollectFVars_visit(v_expr_207_, v_a_184_);
return v___x_208_;
}
case 1:
{
lean_object* v_fvarId_209_; lean_object* v_fvarSet_210_; uint8_t v___x_211_; 
v_fvarId_209_ = lean_ctor_get(v_x_183_, 0);
lean_inc(v_fvarId_209_);
lean_dec_ref_known(v_x_183_, 1);
v_fvarSet_210_ = lean_ctor_get(v_a_184_, 1);
v___x_211_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg(v_fvarId_209_, v_fvarSet_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_CollectFVars_State_add(v_a_184_, v_fvarId_209_);
return v___x_212_;
}
else
{
lean_dec(v_fvarId_209_);
return v_a_184_;
}
}
default: 
{
lean_dec_ref(v_x_183_);
return v_a_184_;
}
}
v___jp_185_:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = l_Lean_CollectFVars_visit(v_d_186_, v___y_188_);
v___x_190_ = l_Lean_CollectFVars_visit(v_b_187_, v___x_189_);
return v___x_190_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectFVars_visit(lean_object* v_e_213_, lean_object* v_s_214_){
_start:
{
uint8_t v___x_215_; 
v___x_215_ = l_Lean_Expr_hasFVar(v_e_213_);
if (v___x_215_ == 0)
{
lean_dec_ref(v_e_213_);
return v_s_214_;
}
else
{
uint8_t v___x_216_; 
v___x_216_ = l_Lean_Expr_isFVar(v_e_213_);
if (v___x_216_ == 0)
{
lean_object* v_visited_217_; lean_object* v_fvarSet_218_; lean_object* v_fvarIds_219_; uint8_t v___x_220_; 
v_visited_217_ = lean_ctor_get(v_s_214_, 0);
v_fvarSet_218_ = lean_ctor_get(v_s_214_, 1);
v_fvarIds_219_ = lean_ctor_get(v_s_214_, 2);
v___x_220_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg(v_visited_217_, v_e_213_);
if (v___x_220_ == 0)
{
lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_230_; 
lean_inc_ref(v_fvarIds_219_);
lean_inc(v_fvarSet_218_);
lean_inc_ref(v_visited_217_);
v_isSharedCheck_230_ = !lean_is_exclusive(v_s_214_);
if (v_isSharedCheck_230_ == 0)
{
lean_object* v_unused_231_; lean_object* v_unused_232_; lean_object* v_unused_233_; 
v_unused_231_ = lean_ctor_get(v_s_214_, 2);
lean_dec(v_unused_231_);
v_unused_232_ = lean_ctor_get(v_s_214_, 1);
lean_dec(v_unused_232_);
v_unused_233_ = lean_ctor_get(v_s_214_, 0);
lean_dec(v_unused_233_);
v___x_222_ = v_s_214_;
v_isShared_223_ = v_isSharedCheck_230_;
goto v_resetjp_221_;
}
else
{
lean_dec(v_s_214_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_230_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_224_ = lean_box(0);
lean_inc_ref(v_e_213_);
v___x_225_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1___redArg(v_visited_217_, v_e_213_, v___x_224_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v___x_225_);
v___x_227_ = v___x_222_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_fvarSet_218_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v_fvarIds_219_);
v___x_227_ = v_reuseFailAlloc_229_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_228_; 
v___x_228_ = l_Lean_CollectFVars_main(v_e_213_, v___x_227_);
return v___x_228_;
}
}
}
else
{
lean_dec_ref(v_e_213_);
return v_s_214_;
}
}
else
{
lean_object* v___x_234_; 
v___x_234_ = l_Lean_CollectFVars_main(v_e_213_, v_s_214_);
return v___x_234_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0(lean_object* v_00_u03b2_235_, lean_object* v_m_236_, lean_object* v_a_237_){
_start:
{
uint8_t v___x_238_; 
v___x_238_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___redArg(v_m_236_, v_a_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0___boxed(lean_object* v_00_u03b2_239_, lean_object* v_m_240_, lean_object* v_a_241_){
_start:
{
uint8_t v_res_242_; lean_object* v_r_243_; 
v_res_242_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0(v_00_u03b2_239_, v_m_240_, v_a_241_);
lean_dec_ref(v_a_241_);
lean_dec_ref(v_m_240_);
v_r_243_ = lean_box(v_res_242_);
return v_r_243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1(lean_object* v_00_u03b2_244_, lean_object* v_m_245_, lean_object* v_a_246_, lean_object* v_b_247_){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1___redArg(v_m_245_, v_a_246_, v_b_247_);
return v___x_248_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3(lean_object* v_00_u03b2_249_, lean_object* v_k_250_, lean_object* v_t_251_){
_start:
{
uint8_t v___x_252_; 
v___x_252_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___redArg(v_k_250_, v_t_251_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3___boxed(lean_object* v_00_u03b2_253_, lean_object* v_k_254_, lean_object* v_t_255_){
_start:
{
uint8_t v_res_256_; lean_object* v_r_257_; 
v_res_256_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_CollectFVars_main_spec__3(v_00_u03b2_253_, v_k_254_, v_t_255_);
lean_dec(v_t_255_);
lean_dec(v_k_254_);
v_r_257_ = lean_box(v_res_256_);
return v_r_257_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0(lean_object* v_00_u03b2_258_, lean_object* v_a_259_, lean_object* v_x_260_){
_start:
{
uint8_t v___x_261_; 
v___x_261_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___redArg(v_a_259_, v_x_260_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0___boxed(lean_object* v_00_u03b2_262_, lean_object* v_a_263_, lean_object* v_x_264_){
_start:
{
uint8_t v_res_265_; lean_object* v_r_266_; 
v_res_265_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_CollectFVars_visit_spec__0_spec__0(v_00_u03b2_262_, v_a_263_, v_x_264_);
lean_dec(v_x_264_);
lean_dec_ref(v_a_263_);
v_r_266_ = lean_box(v_res_265_);
return v_r_266_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2(lean_object* v_00_u03b2_267_, lean_object* v_data_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2___redArg(v_data_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_270_, lean_object* v_i_271_, lean_object* v_source_272_, lean_object* v_target_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4___redArg(v_i_271_, v_source_272_, v_target_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_275_, lean_object* v_x_276_, lean_object* v_x_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_CollectFVars_visit_spec__1_spec__2_spec__4_spec__6___redArg(v_x_276_, v_x_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectFVars(lean_object* v_s_279_, lean_object* v_e_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_Lean_CollectFVars_main(v_e_280_, v_s_279_);
return v___x_281_;
}
}
lean_object* runtime_initialize_Lean_LocalContext(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_LocalContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_CollectFVars_instEmptyCollectionState = _init_l_Lean_CollectFVars_instEmptyCollectionState();
lean_mark_persistent(l_Lean_CollectFVars_instEmptyCollectionState);
l_Lean_CollectFVars_instInhabitedState = _init_l_Lean_CollectFVars_instInhabitedState();
lean_mark_persistent(l_Lean_CollectFVars_instInhabitedState);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_CollectFVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_LocalContext(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_LocalContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_CollectFVars(builtin);
}
#ifdef __cplusplus
}
#endif
