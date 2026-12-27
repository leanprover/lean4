// Lean compiler output
// Module: Lean.Meta.Sym.OccursCheck
// Imports: public import Lean.Meta.Sym.SymM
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
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_occursCheck___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_occursCheck___closed__0;
static lean_once_cell_t l_Lean_Meta_Sym_occursCheck___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_occursCheck___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_occursCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_occursCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(lean_object* v_mvarId_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_mctx_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_4_ = lean_st_ref_get(v___y_2_);
v_mctx_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_mctx_5_);
lean_dec(v___x_4_);
v___x_6_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_5_, v_mvarId_1_);
lean_dec_ref(v_mctx_5_);
v___x_7_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7_, 0, v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg___boxed(lean_object* v_mvarId_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(v_mvarId_8_, v___y_9_);
lean_dec(v___y_9_);
lean_dec(v_mvarId_8_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0(lean_object* v_mvarId_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(v_mvarId_12_, v___y_17_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___boxed(lean_object* v_mvarId_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0(v_mvarId_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec(v_mvarId_22_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(lean_object* v_mvarId_32_, lean_object* v___y_33_){
_start:
{
lean_object* v___x_35_; lean_object* v_mctx_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_35_ = lean_st_ref_get(v___y_33_);
v_mctx_36_ = lean_ctor_get(v___x_35_, 0);
lean_inc_ref(v_mctx_36_);
lean_dec(v___x_35_);
v___x_37_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_36_, v_mvarId_32_);
lean_dec_ref(v_mctx_36_);
v___x_38_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg___boxed(lean_object* v_mvarId_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(v_mvarId_39_, v___y_40_);
lean_dec(v___y_40_);
lean_dec(v_mvarId_39_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1(lean_object* v_mvarId_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(v_mvarId_43_, v___y_48_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___boxed(lean_object* v_mvarId_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1(v_mvarId_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec(v_mvarId_53_);
return v_res_62_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(lean_object* v_a_63_, lean_object* v_x_64_){
_start:
{
if (!lean_is_scalar(v_x_64_))
{
lean_object* v_key_66_; lean_object* v_tail_67_; size_t v___x_68_; size_t v___x_69_; uint8_t v___x_70_; 
v_key_66_ = lean_ctor_get(v_x_64_, 0);
v_tail_67_ = lean_ctor_get(v_x_64_, 2);
v___x_68_ = lean_ptr_addr(v_key_66_);
v___x_69_ = lean_ptr_addr(v_a_63_);
v___x_70_ = lean_usize_dec_eq(v___x_68_, v___x_69_);
if (v___x_70_ == 0)
{
v_x_64_ = v_tail_67_;
goto _start;
}
else
{
return v___x_70_;
}
}
else
{
uint8_t v___x_65_; 
v___x_65_ = 0;
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg___boxed(lean_object* v_a_72_, lean_object* v_x_73_){
_start:
{
uint8_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_72_, v_x_73_);
lean_dec(v_x_73_);
lean_dec_ref(v_a_72_);
v_r_75_ = lean_box(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(lean_object* v_m_76_, lean_object* v_a_77_){
_start:
{
lean_object* v_buckets_78_; lean_object* v___x_79_; size_t v___x_80_; size_t v___x_81_; size_t v___x_82_; uint64_t v___x_83_; uint64_t v___x_84_; uint64_t v___x_85_; uint64_t v_fold_86_; uint64_t v___x_87_; uint64_t v___x_88_; uint64_t v___x_89_; size_t v___x_90_; size_t v___x_91_; size_t v___x_92_; size_t v___x_93_; size_t v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; 
v_buckets_78_ = lean_ctor_get(v_m_76_, 1);
v___x_79_ = lean_array_get_size(v_buckets_78_);
v___x_80_ = lean_ptr_addr(v_a_77_);
v___x_81_ = ((size_t)3ULL);
v___x_82_ = lean_usize_shift_right(v___x_80_, v___x_81_);
v___x_83_ = lean_usize_to_uint64(v___x_82_);
v___x_84_ = 32ULL;
v___x_85_ = lean_uint64_shift_right(v___x_83_, v___x_84_);
v_fold_86_ = lean_uint64_xor(v___x_83_, v___x_85_);
v___x_87_ = 16ULL;
v___x_88_ = lean_uint64_shift_right(v_fold_86_, v___x_87_);
v___x_89_ = lean_uint64_xor(v_fold_86_, v___x_88_);
v___x_90_ = lean_uint64_to_usize(v___x_89_);
v___x_91_ = lean_usize_of_nat(v___x_79_);
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_sub(v___x_91_, v___x_92_);
v___x_94_ = lean_usize_land(v___x_90_, v___x_93_);
v___x_95_ = lean_array_uget_borrowed(v_buckets_78_, v___x_94_);
v___x_96_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_77_, v___x_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg___boxed(lean_object* v_m_97_, lean_object* v_a_98_){
_start:
{
uint8_t v_res_99_; lean_object* v_r_100_; 
v_res_99_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(v_m_97_, v_a_98_);
lean_dec_ref(v_a_98_);
lean_dec_ref(v_m_97_);
v_r_100_ = lean_box(v_res_99_);
return v_r_100_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(lean_object* v_x_101_, lean_object* v_x_102_){
_start:
{
if (!lean_is_scalar(v_x_102_))
{
lean_object* v_key_103_; lean_object* v_value_104_; lean_object* v_tail_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_131_; 
v_key_103_ = lean_ctor_get(v_x_102_, 0);
v_value_104_ = lean_ctor_get(v_x_102_, 1);
v_tail_105_ = lean_ctor_get(v_x_102_, 2);
v_isSharedCheck_131_ = !lean_is_exclusive(v_x_102_);
if (v_isSharedCheck_131_ == 0)
{
v___x_107_ = v_x_102_;
v_isShared_108_ = v_isSharedCheck_131_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_tail_105_);
lean_inc(v_value_104_);
lean_inc(v_key_103_);
lean_dec(v_x_102_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_131_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_109_; size_t v___x_110_; size_t v___x_111_; size_t v___x_112_; uint64_t v___x_113_; uint64_t v___x_114_; uint64_t v___x_115_; uint64_t v_fold_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; size_t v___x_120_; size_t v___x_121_; size_t v___x_122_; size_t v___x_123_; size_t v___x_124_; lean_object* v___x_125_; lean_object* v___x_127_; 
v___x_109_ = lean_array_get_size(v_x_101_);
v___x_110_ = lean_ptr_addr(v_key_103_);
v___x_111_ = ((size_t)3ULL);
v___x_112_ = lean_usize_shift_right(v___x_110_, v___x_111_);
v___x_113_ = lean_usize_to_uint64(v___x_112_);
v___x_114_ = 32ULL;
v___x_115_ = lean_uint64_shift_right(v___x_113_, v___x_114_);
v_fold_116_ = lean_uint64_xor(v___x_113_, v___x_115_);
v___x_117_ = 16ULL;
v___x_118_ = lean_uint64_shift_right(v_fold_116_, v___x_117_);
v___x_119_ = lean_uint64_xor(v_fold_116_, v___x_118_);
v___x_120_ = lean_uint64_to_usize(v___x_119_);
v___x_121_ = lean_usize_of_nat(v___x_109_);
v___x_122_ = ((size_t)1ULL);
v___x_123_ = lean_usize_sub(v___x_121_, v___x_122_);
v___x_124_ = lean_usize_land(v___x_120_, v___x_123_);
v___x_125_ = lean_array_uget_borrowed(v_x_101_, v___x_124_);
lean_inc(v___x_125_);
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 2, v___x_125_);
v___x_127_ = v___x_107_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_key_103_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_value_104_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v___x_125_);
v___x_127_ = v_reuseFailAlloc_130_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_128_; 
v___x_128_ = lean_array_uset(v_x_101_, v___x_124_, v___x_127_);
v_x_101_ = v___x_128_;
v_x_102_ = v_tail_105_;
goto _start;
}
}
}
else
{
return v_x_101_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(lean_object* v_i_132_, lean_object* v_source_133_, lean_object* v_target_134_){
_start:
{
lean_object* v___x_135_; uint8_t v___x_136_; 
v___x_135_ = lean_array_get_size(v_source_133_);
v___x_136_ = lean_nat_dec_lt(v_i_132_, v___x_135_);
if (v___x_136_ == 0)
{
lean_dec_ref(v_source_133_);
lean_dec(v_i_132_);
return v_target_134_;
}
else
{
lean_object* v_xs_137_; lean_object* v_es_138_; lean_object* v___x_139_; lean_object* v_source_140_; lean_object* v_target_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v_xs_137_ = lean_ensure_exclusive_array(v_source_133_);
v_es_138_ = lean_array_fget_borrowed(v_xs_137_, v_i_132_);
v___x_139_ = lean_box(0);
v_source_140_ = lean_array_fset_exclusive_no_dec(v_xs_137_, v_i_132_, v___x_139_);
v_target_141_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(v_target_134_, v_es_138_);
v___x_142_ = lean_unsigned_to_nat(1u);
v___x_143_ = lean_nat_add(v_i_132_, v___x_142_);
lean_dec(v_i_132_);
v_i_132_ = v___x_143_;
v_source_133_ = v_source_140_;
v_target_134_ = v_target_141_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(lean_object* v_data_145_){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v_nbuckets_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_146_ = lean_array_get_size(v_data_145_);
v___x_147_ = lean_unsigned_to_nat(2u);
v_nbuckets_148_ = lean_nat_mul(v___x_146_, v___x_147_);
v___x_149_ = lean_unsigned_to_nat(0u);
v___x_150_ = lean_box(0);
v___x_151_ = lean_mk_array(v_nbuckets_148_, v___x_150_);
v___x_152_ = lean_array_propagate_mark(v_data_145_, v___x_151_);
v___x_153_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(v___x_149_, v_data_145_, v___x_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(lean_object* v_m_154_, lean_object* v_a_155_, lean_object* v_b_156_){
_start:
{
lean_object* v_size_157_; lean_object* v_buckets_158_; lean_object* v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; uint64_t v___x_163_; uint64_t v___x_164_; uint64_t v___x_165_; uint64_t v_fold_166_; uint64_t v___x_167_; uint64_t v___x_168_; uint64_t v___x_169_; size_t v___x_170_; size_t v___x_171_; size_t v___x_172_; size_t v___x_173_; size_t v___x_174_; lean_object* v_bkt_175_; uint8_t v___x_176_; 
v_size_157_ = lean_ctor_get(v_m_154_, 0);
v_buckets_158_ = lean_ctor_get(v_m_154_, 1);
v___x_159_ = lean_array_get_size(v_buckets_158_);
v___x_160_ = lean_ptr_addr(v_a_155_);
v___x_161_ = ((size_t)3ULL);
v___x_162_ = lean_usize_shift_right(v___x_160_, v___x_161_);
v___x_163_ = lean_usize_to_uint64(v___x_162_);
v___x_164_ = 32ULL;
v___x_165_ = lean_uint64_shift_right(v___x_163_, v___x_164_);
v_fold_166_ = lean_uint64_xor(v___x_163_, v___x_165_);
v___x_167_ = 16ULL;
v___x_168_ = lean_uint64_shift_right(v_fold_166_, v___x_167_);
v___x_169_ = lean_uint64_xor(v_fold_166_, v___x_168_);
v___x_170_ = lean_uint64_to_usize(v___x_169_);
v___x_171_ = lean_usize_of_nat(v___x_159_);
v___x_172_ = ((size_t)1ULL);
v___x_173_ = lean_usize_sub(v___x_171_, v___x_172_);
v___x_174_ = lean_usize_land(v___x_170_, v___x_173_);
v_bkt_175_ = lean_array_uget_borrowed(v_buckets_158_, v___x_174_);
v___x_176_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_155_, v_bkt_175_);
if (v___x_176_ == 0)
{
lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_197_; 
lean_inc_ref(v_buckets_158_);
lean_inc(v_size_157_);
v_isSharedCheck_197_ = !lean_is_exclusive(v_m_154_);
if (v_isSharedCheck_197_ == 0)
{
lean_object* v_unused_198_; lean_object* v_unused_199_; 
v_unused_198_ = lean_ctor_get(v_m_154_, 1);
lean_dec(v_unused_198_);
v_unused_199_ = lean_ctor_get(v_m_154_, 0);
lean_dec(v_unused_199_);
v___x_178_ = v_m_154_;
v_isShared_179_ = v_isSharedCheck_197_;
goto v_resetjp_177_;
}
else
{
lean_dec(v_m_154_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_197_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v___x_180_; lean_object* v_size_x27_181_; lean_object* v___x_182_; lean_object* v_buckets_x27_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_180_ = lean_unsigned_to_nat(1u);
v_size_x27_181_ = lean_nat_add(v_size_157_, v___x_180_);
lean_dec(v_size_157_);
lean_inc(v_bkt_175_);
v___x_182_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_182_, 0, v_a_155_);
lean_ctor_set(v___x_182_, 1, v_b_156_);
lean_ctor_set(v___x_182_, 2, v_bkt_175_);
v_buckets_x27_183_ = lean_array_uset(v_buckets_158_, v___x_174_, v___x_182_);
v___x_184_ = lean_unsigned_to_nat(4u);
v___x_185_ = lean_nat_mul(v_size_x27_181_, v___x_184_);
v___x_186_ = lean_unsigned_to_nat(3u);
v___x_187_ = lean_nat_div(v___x_185_, v___x_186_);
lean_dec(v___x_185_);
v___x_188_ = lean_array_get_size(v_buckets_x27_183_);
v___x_189_ = lean_nat_dec_le(v___x_187_, v___x_188_);
lean_dec(v___x_187_);
if (v___x_189_ == 0)
{
lean_object* v_val_190_; lean_object* v___x_192_; 
v_val_190_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(v_buckets_x27_183_);
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 1, v_val_190_);
lean_ctor_set(v___x_178_, 0, v_size_x27_181_);
v___x_192_ = v___x_178_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_size_x27_181_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_val_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
else
{
lean_object* v___x_195_; 
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 1, v_buckets_x27_183_);
lean_ctor_set(v___x_178_, 0, v_size_x27_181_);
v___x_195_ = v___x_178_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_size_x27_181_);
lean_ctor_set(v_reuseFailAlloc_196_, 1, v_buckets_x27_183_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
}
else
{
lean_dec(v_b_156_);
lean_dec_ref(v_a_155_);
return v_m_154_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(lean_object* v_mvarId_200_, lean_object* v_e_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
lean_object* v_d_211_; lean_object* v_b_212_; lean_object* v___y_213_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v___y_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_219_; uint8_t v___x_224_; 
v___x_224_ = l_Lean_Expr_hasExprMVar(v_e_201_);
if (v___x_224_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; 
lean_dec_ref(v_e_201_);
v___x_225_ = lean_box(v___x_224_);
v___x_226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
return v___x_226_;
}
else
{
if (lean_ptr_tag(v_e_201_) == 2)
{
lean_object* v_mvarId_227_; uint8_t v___x_228_; 
v_mvarId_227_ = lean_ctor_get(v_e_201_, 0);
lean_inc(v_mvarId_227_);
lean_dec_ref_known(v_e_201_, 1);
v___x_228_ = l_Lean_instBEqMVarId_beq(v_mvarId_227_, v_mvarId_200_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; 
v___x_229_ = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(v_mvarId_227_, v_a_206_);
if (lean_ptr_tag(v___x_229_) == 0)
{
lean_object* v_a_230_; 
v_a_230_ = lean_ctor_get(v___x_229_, 0);
lean_inc(v_a_230_);
lean_dec_ref_known(v___x_229_, 1);
if (lean_obj_tag(v_a_230_) == 1)
{
lean_object* v_val_231_; 
lean_dec(v_mvarId_227_);
v_val_231_ = lean_ctor_get(v_a_230_, 0);
lean_inc(v_val_231_);
lean_dec_ref_known(v_a_230_, 1);
v_e_201_ = v_val_231_;
goto _start;
}
else
{
lean_object* v___x_233_; 
lean_dec(v_a_230_);
v___x_233_ = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(v_mvarId_227_, v_a_206_);
lean_dec(v_mvarId_227_);
if (lean_ptr_tag(v___x_233_) == 0)
{
lean_object* v_a_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_246_; 
v_a_234_ = lean_ctor_get(v___x_233_, 0);
v_isSharedCheck_246_ = !lean_is_exclusive(v___x_233_);
if (v_isSharedCheck_246_ == 0)
{
v___x_236_ = v___x_233_;
v_isShared_237_ = v_isSharedCheck_246_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_a_234_);
lean_dec(v___x_233_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_246_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
if (lean_obj_tag(v_a_234_) == 1)
{
lean_object* v_val_238_; lean_object* v_mvarIdPending_239_; lean_object* v___x_240_; 
lean_del_object(v___x_236_);
v_val_238_ = lean_ctor_get(v_a_234_, 0);
lean_inc(v_val_238_);
lean_dec_ref_known(v_a_234_, 1);
v_mvarIdPending_239_ = lean_ctor_get(v_val_238_, 1);
lean_inc(v_mvarIdPending_239_);
lean_dec(v_val_238_);
v___x_240_ = l_Lean_mkMVar(v_mvarIdPending_239_);
v_e_201_ = v___x_240_;
goto _start;
}
else
{
lean_object* v___x_242_; lean_object* v___x_244_; 
lean_dec(v_a_234_);
v___x_242_ = lean_box(v___x_228_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 0, v___x_242_);
v___x_244_ = v___x_236_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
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
lean_object* v_a_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_254_; 
v_a_247_ = lean_ctor_get(v___x_233_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_233_);
if (v_isSharedCheck_254_ == 0)
{
v___x_249_ = v___x_233_;
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_a_247_);
lean_dec(v___x_233_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_252_; 
if (v_isShared_250_ == 0)
{
v___x_252_ = v___x_249_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_a_247_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
}
}
else
{
lean_object* v_a_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_262_; 
lean_dec(v_mvarId_227_);
v_a_255_ = lean_ctor_get(v___x_229_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_229_);
if (v_isSharedCheck_262_ == 0)
{
v___x_257_ = v___x_229_;
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_a_255_);
lean_dec(v___x_229_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_260_; 
if (v_isShared_258_ == 0)
{
v___x_260_ = v___x_257_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_a_255_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; 
lean_dec(v_mvarId_227_);
v___x_263_ = lean_box(v___x_224_);
v___x_264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_264_, 0, v___x_263_);
return v___x_264_;
}
}
else
{
uint8_t v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v___x_265_ = 0;
v___x_266_ = lean_st_ref_get(v_a_202_);
v___x_267_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(v___x_266_, v_e_201_);
lean_dec(v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_268_ = lean_st_ref_take(v_a_202_);
v___x_269_ = lean_box(0);
lean_inc_ref(v_e_201_);
v___x_270_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(v___x_268_, v_e_201_, v___x_269_);
v___x_271_ = lean_st_ref_put(v_a_202_, v___x_270_);
switch(lean_ptr_tag(v_e_201_))
{
case 5:
{
lean_object* v_fn_272_; lean_object* v_arg_273_; lean_object* v___x_274_; 
v_fn_272_ = lean_ctor_get(v_e_201_, 0);
lean_inc_ref(v_fn_272_);
v_arg_273_ = lean_ctor_get(v_e_201_, 1);
lean_inc_ref(v_arg_273_);
lean_dec_ref_known(v_e_201_, 2);
v___x_274_ = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_200_, v_fn_272_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
if (lean_ptr_tag(v___x_274_) == 0)
{
lean_object* v_a_275_; uint8_t v___x_276_; 
v_a_275_ = lean_ctor_get(v___x_274_, 0);
v___x_276_ = lean_unbox(v_a_275_);
if (v___x_276_ == 0)
{
lean_dec_ref_known(v___x_274_, 1);
v_e_201_ = v_arg_273_;
goto _start;
}
else
{
lean_dec_ref(v_arg_273_);
return v___x_274_;
}
}
else
{
lean_dec_ref(v_arg_273_);
return v___x_274_;
}
}
case 6:
{
lean_object* v_binderType_278_; lean_object* v_body_279_; 
v_binderType_278_ = lean_ctor_get(v_e_201_, 1);
lean_inc_ref(v_binderType_278_);
v_body_279_ = lean_ctor_get(v_e_201_, 2);
lean_inc_ref(v_body_279_);
lean_dec_ref_known(v_e_201_, 3);
v_d_211_ = v_binderType_278_;
v_b_212_ = v_body_279_;
v___y_213_ = v_a_202_;
v___y_214_ = v_a_203_;
v___y_215_ = v_a_204_;
v___y_216_ = v_a_205_;
v___y_217_ = v_a_206_;
v___y_218_ = v_a_207_;
v___y_219_ = v_a_208_;
goto v___jp_210_;
}
case 7:
{
lean_object* v_binderType_280_; lean_object* v_body_281_; 
v_binderType_280_ = lean_ctor_get(v_e_201_, 1);
lean_inc_ref(v_binderType_280_);
v_body_281_ = lean_ctor_get(v_e_201_, 2);
lean_inc_ref(v_body_281_);
lean_dec_ref_known(v_e_201_, 3);
v_d_211_ = v_binderType_280_;
v_b_212_ = v_body_281_;
v___y_213_ = v_a_202_;
v___y_214_ = v_a_203_;
v___y_215_ = v_a_204_;
v___y_216_ = v_a_205_;
v___y_217_ = v_a_206_;
v___y_218_ = v_a_207_;
v___y_219_ = v_a_208_;
goto v___jp_210_;
}
case 8:
{
lean_object* v_type_282_; lean_object* v_value_283_; lean_object* v_body_284_; lean_object* v___x_285_; 
v_type_282_ = lean_ctor_get(v_e_201_, 1);
lean_inc_ref(v_type_282_);
v_value_283_ = lean_ctor_get(v_e_201_, 2);
lean_inc_ref(v_value_283_);
v_body_284_ = lean_ctor_get(v_e_201_, 3);
lean_inc_ref(v_body_284_);
lean_dec_ref_known(v_e_201_, 4);
v___x_285_ = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_200_, v_type_282_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
if (lean_ptr_tag(v___x_285_) == 0)
{
lean_object* v_a_286_; uint8_t v___x_287_; 
v_a_286_ = lean_ctor_get(v___x_285_, 0);
v___x_287_ = lean_unbox(v_a_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; 
lean_dec_ref_known(v___x_285_, 1);
v___x_288_ = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_200_, v_value_283_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
if (lean_ptr_tag(v___x_288_) == 0)
{
lean_object* v_a_289_; uint8_t v___x_290_; 
v_a_289_ = lean_ctor_get(v___x_288_, 0);
v___x_290_ = lean_unbox(v_a_289_);
if (v___x_290_ == 0)
{
lean_dec_ref_known(v___x_288_, 1);
v_e_201_ = v_body_284_;
goto _start;
}
else
{
lean_dec_ref(v_body_284_);
return v___x_288_;
}
}
else
{
lean_dec_ref(v_body_284_);
return v___x_288_;
}
}
else
{
lean_dec_ref(v_body_284_);
lean_dec_ref(v_value_283_);
return v___x_285_;
}
}
else
{
lean_dec_ref(v_body_284_);
lean_dec_ref(v_value_283_);
return v___x_285_;
}
}
case 10:
{
lean_object* v_expr_292_; 
v_expr_292_ = lean_ctor_get(v_e_201_, 1);
lean_inc_ref(v_expr_292_);
lean_dec_ref_known(v_e_201_, 2);
v_e_201_ = v_expr_292_;
goto _start;
}
case 11:
{
lean_object* v_struct_294_; 
v_struct_294_ = lean_ctor_get(v_e_201_, 2);
lean_inc_ref(v_struct_294_);
lean_dec_ref_known(v_e_201_, 3);
v_e_201_ = v_struct_294_;
goto _start;
}
default: 
{
lean_object* v___x_296_; lean_object* v___x_297_; 
lean_dec_ref(v_e_201_);
v___x_296_ = lean_box(v___x_267_);
v___x_297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
return v___x_297_;
}
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; 
lean_dec_ref(v_e_201_);
v___x_298_ = lean_box(v___x_265_);
v___x_299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
return v___x_299_;
}
}
}
v___jp_210_:
{
lean_object* v___x_220_; 
v___x_220_ = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_200_, v_d_211_, v___y_213_, v___y_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
if (lean_ptr_tag(v___x_220_) == 0)
{
lean_object* v_a_221_; uint8_t v___x_222_; 
v_a_221_ = lean_ctor_get(v___x_220_, 0);
v___x_222_ = lean_unbox(v_a_221_);
if (v___x_222_ == 0)
{
lean_dec_ref_known(v___x_220_, 1);
v_e_201_ = v_b_212_;
v_a_202_ = v___y_213_;
v_a_203_ = v___y_214_;
v_a_204_ = v___y_215_;
v_a_205_ = v___y_216_;
v_a_206_ = v___y_217_;
v_a_207_ = v___y_218_;
v_a_208_ = v___y_219_;
goto _start;
}
else
{
lean_dec_ref(v_b_212_);
return v___x_220_;
}
}
else
{
lean_dec_ref(v_b_212_);
return v___x_220_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn___boxed(lean_object* v_mvarId_300_, lean_object* v_e_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_300_, v_e_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec(v_a_302_);
lean_dec(v_mvarId_300_);
return v_res_310_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2(lean_object* v_00_u03b2_311_, lean_object* v_m_312_, lean_object* v_a_313_){
_start:
{
uint8_t v___x_314_; 
v___x_314_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(v_m_312_, v_a_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___boxed(lean_object* v_00_u03b2_315_, lean_object* v_m_316_, lean_object* v_a_317_){
_start:
{
uint8_t v_res_318_; lean_object* v_r_319_; 
v_res_318_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2(v_00_u03b2_315_, v_m_316_, v_a_317_);
lean_dec_ref(v_a_317_);
lean_dec_ref(v_m_316_);
v_r_319_ = lean_box(v_res_318_);
return v_r_319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3(lean_object* v_00_u03b2_320_, lean_object* v_m_321_, lean_object* v_a_322_, lean_object* v_b_323_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(v_m_321_, v_a_322_, v_b_323_);
return v___x_324_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2(lean_object* v_00_u03b2_325_, lean_object* v_a_326_, lean_object* v_x_327_){
_start:
{
uint8_t v___x_328_; 
v___x_328_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_326_, v_x_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___boxed(lean_object* v_00_u03b2_329_, lean_object* v_a_330_, lean_object* v_x_331_){
_start:
{
uint8_t v_res_332_; lean_object* v_r_333_; 
v_res_332_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2(v_00_u03b2_329_, v_a_330_, v_x_331_);
lean_dec(v_x_331_);
lean_dec_ref(v_a_330_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4(lean_object* v_00_u03b2_334_, lean_object* v_data_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(v_data_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_337_, lean_object* v_i_338_, lean_object* v_source_339_, lean_object* v_target_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(v_i_338_, v_source_339_, v_target_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_342_, lean_object* v_x_343_, lean_object* v_x_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(v_x_343_, v_x_344_);
return v___x_345_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_occursCheck___closed__0(void){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_346_ = lean_box(0);
v___x_347_ = lean_unsigned_to_nat(16u);
v___x_348_ = lean_mk_array(v___x_347_, v___x_346_);
return v___x_348_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_occursCheck___closed__1(void){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_349_ = lean_obj_once(&l_Lean_Meta_Sym_occursCheck___closed__0, &l_Lean_Meta_Sym_occursCheck___closed__0_once, _init_l_Lean_Meta_Sym_occursCheck___closed__0);
v___x_350_ = lean_unsigned_to_nat(0u);
v___x_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v___x_349_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_occursCheck(lean_object* v_mvarId_352_, lean_object* v_e_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
uint8_t v___x_361_; 
v___x_361_ = l_Lean_Expr_hasExprMVar(v_e_353_);
if (v___x_361_ == 0)
{
uint8_t v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
lean_dec_ref(v_e_353_);
v___x_362_ = 1;
v___x_363_ = lean_box(v___x_362_);
v___x_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
return v___x_364_;
}
else
{
uint8_t v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_365_ = 0;
v___x_366_ = lean_obj_once(&l_Lean_Meta_Sym_occursCheck___closed__1, &l_Lean_Meta_Sym_occursCheck___closed__1_once, _init_l_Lean_Meta_Sym_occursCheck___closed__1);
v___x_367_ = lean_st_mk_ref(v___x_366_);
v___x_368_ = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_352_, v_e_353_, v___x_367_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
if (lean_ptr_tag(v___x_368_) == 0)
{
lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_383_; 
v_a_369_ = lean_ctor_get(v___x_368_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_383_ == 0)
{
v___x_371_ = v___x_368_;
v_isShared_372_ = v_isSharedCheck_383_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v___x_368_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_383_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = lean_st_ref_get(v___x_367_);
lean_dec(v___x_367_);
lean_dec(v___x_373_);
v___x_374_ = lean_unbox(v_a_369_);
lean_dec(v_a_369_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v___x_377_; 
v___x_375_ = lean_box(v___x_361_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v___x_375_);
v___x_377_ = v___x_371_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
else
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_box(v___x_365_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v___x_379_);
v___x_381_ = v___x_371_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
}
else
{
lean_dec(v___x_367_);
return v___x_368_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_occursCheck___boxed(lean_object* v_mvarId_384_, lean_object* v_e_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lean_Meta_Sym_occursCheck(v_mvarId_384_, v_e_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_);
lean_dec(v_a_391_);
lean_dec_ref(v_a_390_);
lean_dec(v_a_389_);
lean_dec_ref(v_a_388_);
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_mvarId_384_);
return v_res_393_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_OccursCheck(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_OccursCheck(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_OccursCheck(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_OccursCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_OccursCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_OccursCheck(builtin);
}
#ifdef __cplusplus
}
#endif
