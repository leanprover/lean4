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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_occursCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_occursCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(lean_object* v_mvarId_1_, lean_object* v___y_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_mctx_5_; lean_object* v___x_6_; uint8_t v_tag_7_; 
v___x_4_ = lean_st_ref_get(v___y_2_);
v_mctx_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_mctx_5_);
lean_dec(v___x_4_);
v___x_6_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_5_, v_mvarId_1_);
lean_dec_ref(v_mctx_5_);
v_tag_7_ = 0;
struct lean_results_1 _res = {v___x_6_, v_tag_7_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg___boxed(lean_object* v_mvarId_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(v_mvarId_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec(v___y_9_);
lean_dec(v_mvarId_8_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0(lean_object* v_mvarId_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(v_mvarId_12_, v___y_17_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___boxed(lean_object* v_mvarId_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0(v_mvarId_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
lean_dec(v___y_24_);
lean_dec(v_mvarId_23_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(lean_object* v_mvarId_33_, lean_object* v___y_34_){
_start:
{
lean_object* v___x_36_; lean_object* v_mctx_37_; lean_object* v___x_38_; uint8_t v_tag_39_; 
v___x_36_ = lean_st_ref_get(v___y_34_);
v_mctx_37_ = lean_ctor_get(v___x_36_, 0);
lean_inc_ref(v_mctx_37_);
lean_dec(v___x_36_);
v___x_38_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_37_, v_mvarId_33_);
lean_dec_ref(v_mctx_37_);
v_tag_39_ = 0;
struct lean_results_1 _res = {v___x_38_, v_tag_39_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg___boxed(lean_object* v_mvarId_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(v_mvarId_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec(v_mvarId_40_);
return v_res_43_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1(lean_object* v_mvarId_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(v_mvarId_44_, v___y_49_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___boxed(lean_object* v_mvarId_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1(v_mvarId_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec(v___y_56_);
lean_dec(v_mvarId_55_);
return v_res_64_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(lean_object* v_a_65_, lean_object* v_x_66_){
_start:
{
if (!lean_is_scalar(v_x_66_))
{
lean_object* v_key_68_; lean_object* v_tail_69_; size_t v___x_70_; size_t v___x_71_; uint8_t v___x_72_; 
v_key_68_ = lean_ctor_get(v_x_66_, 0);
v_tail_69_ = lean_ctor_get(v_x_66_, 2);
v___x_70_ = lean_ptr_addr(v_key_68_);
v___x_71_ = lean_ptr_addr(v_a_65_);
v___x_72_ = lean_usize_dec_eq(v___x_70_, v___x_71_);
if (v___x_72_ == 0)
{
v_x_66_ = v_tail_69_;
goto _start;
}
else
{
return v___x_72_;
}
}
else
{
uint8_t v___x_67_; 
v___x_67_ = 0;
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg___boxed(lean_object* v_a_74_, lean_object* v_x_75_){
_start:
{
uint8_t v_res_76_; lean_object* v_r_77_; 
v_res_76_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_74_, v_x_75_);
lean_dec(v_x_75_);
lean_dec_ref(v_a_74_);
v_r_77_ = lean_box(v_res_76_);
return v_r_77_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(lean_object* v_m_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_buckets_80_; lean_object* v___x_81_; size_t v___x_82_; size_t v___x_83_; size_t v___x_84_; uint64_t v___x_85_; uint64_t v___x_86_; uint64_t v___x_87_; uint64_t v_fold_88_; uint64_t v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; size_t v___x_92_; size_t v___x_93_; size_t v___x_94_; size_t v___x_95_; size_t v___x_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v_buckets_80_ = lean_ctor_get(v_m_78_, 1);
v___x_81_ = lean_array_get_size(v_buckets_80_);
v___x_82_ = lean_ptr_addr(v_a_79_);
v___x_83_ = ((size_t)3ULL);
v___x_84_ = lean_usize_shift_right(v___x_82_, v___x_83_);
v___x_85_ = lean_usize_to_uint64(v___x_84_);
v___x_86_ = 32ULL;
v___x_87_ = lean_uint64_shift_right(v___x_85_, v___x_86_);
v_fold_88_ = lean_uint64_xor(v___x_85_, v___x_87_);
v___x_89_ = 16ULL;
v___x_90_ = lean_uint64_shift_right(v_fold_88_, v___x_89_);
v___x_91_ = lean_uint64_xor(v_fold_88_, v___x_90_);
v___x_92_ = lean_uint64_to_usize(v___x_91_);
v___x_93_ = lean_usize_of_nat(v___x_81_);
v___x_94_ = ((size_t)1ULL);
v___x_95_ = lean_usize_sub(v___x_93_, v___x_94_);
v___x_96_ = lean_usize_land(v___x_92_, v___x_95_);
v___x_97_ = lean_array_uget_borrowed(v_buckets_80_, v___x_96_);
v___x_98_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_79_, v___x_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg___boxed(lean_object* v_m_99_, lean_object* v_a_100_){
_start:
{
uint8_t v_res_101_; lean_object* v_r_102_; 
v_res_101_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(v_m_99_, v_a_100_);
lean_dec_ref(v_a_100_);
lean_dec_ref(v_m_99_);
v_r_102_ = lean_box(v_res_101_);
return v_r_102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(lean_object* v_x_103_, lean_object* v_x_104_){
_start:
{
if (!lean_is_scalar(v_x_104_))
{
lean_object* v_key_105_; lean_object* v_value_106_; lean_object* v_tail_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_133_; 
v_key_105_ = lean_ctor_get(v_x_104_, 0);
v_value_106_ = lean_ctor_get(v_x_104_, 1);
v_tail_107_ = lean_ctor_get(v_x_104_, 2);
v_isSharedCheck_133_ = !lean_is_exclusive(v_x_104_);
if (v_isSharedCheck_133_ == 0)
{
v___x_109_ = v_x_104_;
v_isShared_110_ = v_isSharedCheck_133_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_tail_107_);
lean_inc(v_value_106_);
lean_inc(v_key_105_);
lean_dec(v_x_104_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_133_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; size_t v___x_112_; size_t v___x_113_; size_t v___x_114_; uint64_t v___x_115_; uint64_t v___x_116_; uint64_t v___x_117_; uint64_t v_fold_118_; uint64_t v___x_119_; uint64_t v___x_120_; uint64_t v___x_121_; size_t v___x_122_; size_t v___x_123_; size_t v___x_124_; size_t v___x_125_; size_t v___x_126_; lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_111_ = lean_array_get_size(v_x_103_);
v___x_112_ = lean_ptr_addr(v_key_105_);
v___x_113_ = ((size_t)3ULL);
v___x_114_ = lean_usize_shift_right(v___x_112_, v___x_113_);
v___x_115_ = lean_usize_to_uint64(v___x_114_);
v___x_116_ = 32ULL;
v___x_117_ = lean_uint64_shift_right(v___x_115_, v___x_116_);
v_fold_118_ = lean_uint64_xor(v___x_115_, v___x_117_);
v___x_119_ = 16ULL;
v___x_120_ = lean_uint64_shift_right(v_fold_118_, v___x_119_);
v___x_121_ = lean_uint64_xor(v_fold_118_, v___x_120_);
v___x_122_ = lean_uint64_to_usize(v___x_121_);
v___x_123_ = lean_usize_of_nat(v___x_111_);
v___x_124_ = ((size_t)1ULL);
v___x_125_ = lean_usize_sub(v___x_123_, v___x_124_);
v___x_126_ = lean_usize_land(v___x_122_, v___x_125_);
v___x_127_ = lean_array_uget_borrowed(v_x_103_, v___x_126_);
lean_inc(v___x_127_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 2, v___x_127_);
v___x_129_ = v___x_109_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_key_105_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_value_106_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v___x_127_);
v___x_129_ = v_reuseFailAlloc_132_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; 
v___x_130_ = lean_array_uset(v_x_103_, v___x_126_, v___x_129_);
v_x_103_ = v___x_130_;
v_x_104_ = v_tail_107_;
goto _start;
}
}
}
else
{
return v_x_103_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(lean_object* v_i_134_, lean_object* v_source_135_, lean_object* v_target_136_){
_start:
{
lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = lean_array_get_size(v_source_135_);
v___x_138_ = lean_nat_dec_lt(v_i_134_, v___x_137_);
if (v___x_138_ == 0)
{
lean_dec_ref(v_source_135_);
lean_dec(v_i_134_);
return v_target_136_;
}
else
{
lean_object* v_xs_139_; lean_object* v_es_140_; lean_object* v___x_141_; lean_object* v_source_142_; lean_object* v_target_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v_xs_139_ = lean_ensure_exclusive_array(v_source_135_);
v_es_140_ = lean_array_fget_borrowed(v_xs_139_, v_i_134_);
v___x_141_ = lean_box(0);
v_source_142_ = lean_array_fset_exclusive_no_dec(v_xs_139_, v_i_134_, v___x_141_);
v_target_143_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(v_target_136_, v_es_140_);
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_nat_add(v_i_134_, v___x_144_);
lean_dec(v_i_134_);
v_i_134_ = v___x_145_;
v_source_135_ = v_source_142_;
v_target_136_ = v_target_143_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(lean_object* v_data_147_){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v_nbuckets_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_148_ = lean_array_get_size(v_data_147_);
v___x_149_ = lean_unsigned_to_nat(2u);
v_nbuckets_150_ = lean_nat_mul(v___x_148_, v___x_149_);
v___x_151_ = lean_unsigned_to_nat(0u);
v___x_152_ = lean_box(0);
v___x_153_ = lean_mk_array(v_nbuckets_150_, v___x_152_);
v___x_154_ = lean_array_propagate_mark(v_data_147_, v___x_153_);
v___x_155_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(v___x_151_, v_data_147_, v___x_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(lean_object* v_m_156_, lean_object* v_a_157_, lean_object* v_b_158_){
_start:
{
lean_object* v_size_159_; lean_object* v_buckets_160_; lean_object* v___x_161_; size_t v___x_162_; size_t v___x_163_; size_t v___x_164_; uint64_t v___x_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v_fold_168_; uint64_t v___x_169_; uint64_t v___x_170_; uint64_t v___x_171_; size_t v___x_172_; size_t v___x_173_; size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; lean_object* v_bkt_177_; uint8_t v___x_178_; 
v_size_159_ = lean_ctor_get(v_m_156_, 0);
v_buckets_160_ = lean_ctor_get(v_m_156_, 1);
v___x_161_ = lean_array_get_size(v_buckets_160_);
v___x_162_ = lean_ptr_addr(v_a_157_);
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
v_bkt_177_ = lean_array_uget_borrowed(v_buckets_160_, v___x_176_);
v___x_178_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_157_, v_bkt_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_199_; 
lean_inc_ref(v_buckets_160_);
lean_inc(v_size_159_);
v_isSharedCheck_199_ = !lean_is_exclusive(v_m_156_);
if (v_isSharedCheck_199_ == 0)
{
lean_object* v_unused_200_; lean_object* v_unused_201_; 
v_unused_200_ = lean_ctor_get(v_m_156_, 1);
lean_dec(v_unused_200_);
v_unused_201_ = lean_ctor_get(v_m_156_, 0);
lean_dec(v_unused_201_);
v___x_180_ = v_m_156_;
v_isShared_181_ = v_isSharedCheck_199_;
goto v_resetjp_179_;
}
else
{
lean_dec(v_m_156_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_199_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_182_; lean_object* v_size_x27_183_; lean_object* v___x_184_; lean_object* v_buckets_x27_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_182_ = lean_unsigned_to_nat(1u);
v_size_x27_183_ = lean_nat_add(v_size_159_, v___x_182_);
lean_dec(v_size_159_);
lean_inc(v_bkt_177_);
v___x_184_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_184_, 0, v_a_157_);
lean_ctor_set(v___x_184_, 1, v_b_158_);
lean_ctor_set(v___x_184_, 2, v_bkt_177_);
v_buckets_x27_185_ = lean_array_uset(v_buckets_160_, v___x_176_, v___x_184_);
v___x_186_ = lean_unsigned_to_nat(4u);
v___x_187_ = lean_nat_mul(v_size_x27_183_, v___x_186_);
v___x_188_ = lean_unsigned_to_nat(3u);
v___x_189_ = lean_nat_div(v___x_187_, v___x_188_);
lean_dec(v___x_187_);
v___x_190_ = lean_array_get_size(v_buckets_x27_185_);
v___x_191_ = lean_nat_dec_le(v___x_189_, v___x_190_);
lean_dec(v___x_189_);
if (v___x_191_ == 0)
{
lean_object* v_val_192_; lean_object* v___x_194_; 
v_val_192_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(v_buckets_x27_185_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 1, v_val_192_);
lean_ctor_set(v___x_180_, 0, v_size_x27_183_);
v___x_194_ = v___x_180_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_size_x27_183_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_val_192_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
return v___x_194_;
}
}
else
{
lean_object* v___x_197_; 
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 1, v_buckets_x27_185_);
lean_ctor_set(v___x_180_, 0, v_size_x27_183_);
v___x_197_ = v___x_180_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v_size_x27_183_);
lean_ctor_set(v_reuseFailAlloc_198_, 1, v_buckets_x27_185_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
}
else
{
lean_dec(v_b_158_);
lean_dec_ref(v_a_157_);
return v_m_156_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(lean_object* v_mvarId_202_, lean_object* v_e_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_){
_start:
{
lean_object* v_d_213_; lean_object* v_b_214_; lean_object* v___y_215_; lean_object* v___y_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; uint8_t v___x_227_; 
v___x_227_ = l_Lean_Expr_hasExprMVar(v_e_203_);
if (v___x_227_ == 0)
{
uint8_t v_tag_228_; lean_object* v___x_229_; 
lean_dec_ref(v_e_203_);
v_tag_228_ = 0;
v___x_229_ = lean_box(v___x_227_);
struct lean_results_1 _res = {v___x_229_, v_tag_228_};
return _res;
}
else
{
if (lean_ptr_tag(v_e_203_) == 2)
{
lean_object* v_mvarId_230_; uint8_t v___x_231_; 
v_mvarId_230_ = lean_ctor_get(v_e_203_, 0);
lean_inc(v_mvarId_230_);
lean_dec_ref_known(v_e_203_, 1);
v___x_231_ = l_Lean_instBEqMVarId_beq(v_mvarId_230_, v_mvarId_202_);
if (v___x_231_ == 0)
{
lean_object* v___y_232_; uint8_t v___y_233_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__0___redArg(v_mvarId_230_, v_a_208_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
if (v___y_233_ == 0)
{
if (lean_obj_tag(v___y_232_) == 1)
{
lean_object* v_val_234_; 
lean_dec(v_mvarId_230_);
v_val_234_ = lean_ctor_get(v___y_232_, 0);
lean_inc(v_val_234_);
lean_dec_ref_known(v___y_232_, 1);
v_e_203_ = v_val_234_;
goto _start;
}
else
{
lean_object* v___y_237_; uint8_t v___y_238_; 
lean_dec(v___y_232_);
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__1___redArg(v_mvarId_230_, v_a_208_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
lean_dec(v_mvarId_230_);
if (v___y_238_ == 0)
{
if (lean_obj_tag(v___y_237_) == 1)
{
lean_object* v_val_239_; lean_object* v_mvarIdPending_240_; lean_object* v___x_241_; 
v_val_239_ = lean_ctor_get(v___y_237_, 0);
lean_inc(v_val_239_);
lean_dec_ref_known(v___y_237_, 1);
v_mvarIdPending_240_ = lean_ctor_get(v_val_239_, 1);
lean_inc(v_mvarIdPending_240_);
lean_dec(v_val_239_);
v___x_241_ = l_Lean_mkMVar(v_mvarIdPending_240_);
v_e_203_ = v___x_241_;
goto _start;
}
else
{
uint8_t v_tag_244_; lean_object* v___x_245_; 
lean_dec(v___y_237_);
v_tag_244_ = 0;
v___x_245_ = lean_box(v___x_231_);
struct lean_results_1 _res = {v___x_245_, v_tag_244_};
return _res;
}
}
else
{
uint8_t v_tag_246_; 
v_tag_246_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_246_};
return _res;
}
}
}
else
{
uint8_t v_tag_247_; 
lean_dec(v_mvarId_230_);
v_tag_247_ = 1;
struct lean_results_1 _res = {v___y_232_, v_tag_247_};
return _res;
}
}
else
{
uint8_t v_tag_248_; lean_object* v___x_249_; 
lean_dec(v_mvarId_230_);
v_tag_248_ = 0;
v___x_249_ = lean_box(v___x_227_);
struct lean_results_1 _res = {v___x_249_, v_tag_248_};
return _res;
}
}
else
{
uint8_t v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_250_ = 0;
v___x_251_ = lean_st_ref_get(v_a_204_);
v___x_252_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(v___x_251_, v_e_203_);
lean_dec(v___x_251_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_253_ = lean_st_ref_take(v_a_204_);
v___x_254_ = lean_box(0);
lean_inc_ref(v_e_203_);
v___x_255_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(v___x_253_, v_e_203_, v___x_254_);
v___x_256_ = lean_st_ref_put(v_a_204_, v___x_255_);
switch(lean_ptr_tag(v_e_203_))
{
case 5:
{
lean_object* v_fn_257_; lean_object* v_arg_258_; lean_object* v___y_259_; uint8_t v___y_260_; 
v_fn_257_ = lean_ctor_get(v_e_203_, 0);
lean_inc_ref(v_fn_257_);
v_arg_258_ = lean_ctor_get(v_e_203_, 1);
lean_inc_ref(v_arg_258_);
lean_dec_ref_known(v_e_203_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_202_, v_fn_257_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
uint8_t v___x_261_; 
v___x_261_ = lean_unbox(v___y_259_);
if (v___x_261_ == 0)
{
lean_dec(v___y_259_);
v_e_203_ = v_arg_258_;
goto _start;
}
else
{
lean_dec_ref(v_arg_258_);
struct lean_results_1 _res = {v___y_259_, v___y_260_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_258_);
struct lean_results_1 _res = {v___y_259_, v___y_260_};
return _res;
}
}
case 6:
{
lean_object* v_binderType_264_; lean_object* v_body_265_; 
v_binderType_264_ = lean_ctor_get(v_e_203_, 1);
lean_inc_ref(v_binderType_264_);
v_body_265_ = lean_ctor_get(v_e_203_, 2);
lean_inc_ref(v_body_265_);
lean_dec_ref_known(v_e_203_, 3);
v_d_213_ = v_binderType_264_;
v_b_214_ = v_body_265_;
v___y_215_ = v_a_204_;
v___y_216_ = v_a_205_;
v___y_217_ = v_a_206_;
v___y_218_ = v_a_207_;
v___y_219_ = v_a_208_;
v___y_220_ = v_a_209_;
v___y_221_ = v_a_210_;
goto v___jp_212_;
}
case 7:
{
lean_object* v_binderType_266_; lean_object* v_body_267_; 
v_binderType_266_ = lean_ctor_get(v_e_203_, 1);
lean_inc_ref(v_binderType_266_);
v_body_267_ = lean_ctor_get(v_e_203_, 2);
lean_inc_ref(v_body_267_);
lean_dec_ref_known(v_e_203_, 3);
v_d_213_ = v_binderType_266_;
v_b_214_ = v_body_267_;
v___y_215_ = v_a_204_;
v___y_216_ = v_a_205_;
v___y_217_ = v_a_206_;
v___y_218_ = v_a_207_;
v___y_219_ = v_a_208_;
v___y_220_ = v_a_209_;
v___y_221_ = v_a_210_;
goto v___jp_212_;
}
case 8:
{
lean_object* v_type_268_; lean_object* v_value_269_; lean_object* v_body_270_; lean_object* v___y_271_; uint8_t v___y_272_; 
v_type_268_ = lean_ctor_get(v_e_203_, 1);
lean_inc_ref(v_type_268_);
v_value_269_ = lean_ctor_get(v_e_203_, 2);
lean_inc_ref(v_value_269_);
v_body_270_ = lean_ctor_get(v_e_203_, 3);
lean_inc_ref(v_body_270_);
lean_dec_ref_known(v_e_203_, 4);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_202_, v_type_268_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_271_ = _res.v0;
v___y_272_ = _res.v1;
}
if (v___y_272_ == 0)
{
uint8_t v___x_273_; 
v___x_273_ = lean_unbox(v___y_271_);
if (v___x_273_ == 0)
{
lean_object* v___y_274_; uint8_t v___y_275_; 
lean_dec(v___y_271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_202_, v_value_269_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
uint8_t v___x_276_; 
v___x_276_ = lean_unbox(v___y_274_);
if (v___x_276_ == 0)
{
lean_dec(v___y_274_);
v_e_203_ = v_body_270_;
goto _start;
}
else
{
lean_dec_ref(v_body_270_);
struct lean_results_1 _res = {v___y_274_, v___y_275_};
return _res;
}
}
else
{
lean_dec_ref(v_body_270_);
struct lean_results_1 _res = {v___y_274_, v___y_275_};
return _res;
}
}
else
{
lean_dec_ref(v_body_270_);
lean_dec_ref(v_value_269_);
struct lean_results_1 _res = {v___y_271_, v___y_272_};
return _res;
}
}
else
{
lean_dec_ref(v_body_270_);
lean_dec_ref(v_value_269_);
struct lean_results_1 _res = {v___y_271_, v___y_272_};
return _res;
}
}
case 10:
{
lean_object* v_expr_279_; 
v_expr_279_ = lean_ctor_get(v_e_203_, 1);
lean_inc_ref(v_expr_279_);
lean_dec_ref_known(v_e_203_, 2);
v_e_203_ = v_expr_279_;
goto _start;
}
case 11:
{
lean_object* v_struct_282_; 
v_struct_282_ = lean_ctor_get(v_e_203_, 2);
lean_inc_ref(v_struct_282_);
lean_dec_ref_known(v_e_203_, 3);
v_e_203_ = v_struct_282_;
goto _start;
}
default: 
{
uint8_t v_tag_285_; lean_object* v___x_286_; 
lean_dec_ref(v_e_203_);
v_tag_285_ = 0;
v___x_286_ = lean_box(v___x_252_);
struct lean_results_1 _res = {v___x_286_, v_tag_285_};
return _res;
}
}
}
else
{
uint8_t v_tag_287_; lean_object* v___x_288_; 
lean_dec_ref(v_e_203_);
v_tag_287_ = 0;
v___x_288_ = lean_box(v___x_250_);
struct lean_results_1 _res = {v___x_288_, v_tag_287_};
return _res;
}
}
}
v___jp_212_:
{
lean_object* v___y_222_; uint8_t v___y_223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_202_, v_d_213_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
if (v___y_223_ == 0)
{
uint8_t v___x_224_; 
v___x_224_ = lean_unbox(v___y_222_);
if (v___x_224_ == 0)
{
lean_dec(v___y_222_);
v_e_203_ = v_b_214_;
v_a_204_ = v___y_215_;
v_a_205_ = v___y_216_;
v_a_206_ = v___y_217_;
v_a_207_ = v___y_218_;
v_a_208_ = v___y_219_;
v_a_209_ = v___y_220_;
v_a_210_ = v___y_221_;
goto _start;
}
else
{
lean_dec_ref(v_b_214_);
struct lean_results_1 _res = {v___y_222_, v___y_223_};
return _res;
}
}
else
{
lean_dec_ref(v_b_214_);
struct lean_results_1 _res = {v___y_222_, v___y_223_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn___boxed(lean_object* v_mvarId_289_, lean_object* v_e_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_289_, v_e_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
v_res_299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_299_, 0, _res.v0);
}
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec(v_mvarId_289_);
return v_res_299_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2(lean_object* v_00_u03b2_300_, lean_object* v_m_301_, lean_object* v_a_302_){
_start:
{
uint8_t v___x_303_; 
v___x_303_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___redArg(v_m_301_, v_a_302_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2___boxed(lean_object* v_00_u03b2_304_, lean_object* v_m_305_, lean_object* v_a_306_){
_start:
{
uint8_t v_res_307_; lean_object* v_r_308_; 
v_res_307_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2(v_00_u03b2_304_, v_m_305_, v_a_306_);
lean_dec_ref(v_a_306_);
lean_dec_ref(v_m_305_);
v_r_308_ = lean_box(v_res_307_);
return v_r_308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3(lean_object* v_00_u03b2_309_, lean_object* v_m_310_, lean_object* v_a_311_, lean_object* v_b_312_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3___redArg(v_m_310_, v_a_311_, v_b_312_);
return v___x_313_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2(lean_object* v_00_u03b2_314_, lean_object* v_a_315_, lean_object* v_x_316_){
_start:
{
uint8_t v___x_317_; 
v___x_317_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___redArg(v_a_315_, v_x_316_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2___boxed(lean_object* v_00_u03b2_318_, lean_object* v_a_319_, lean_object* v_x_320_){
_start:
{
uint8_t v_res_321_; lean_object* v_r_322_; 
v_res_321_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__2_spec__2(v_00_u03b2_318_, v_a_319_, v_x_320_);
lean_dec(v_x_320_);
lean_dec_ref(v_a_319_);
v_r_322_ = lean_box(v_res_321_);
return v_r_322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4(lean_object* v_00_u03b2_323_, lean_object* v_data_324_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4___redArg(v_data_324_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_326_, lean_object* v_i_327_, lean_object* v_source_328_, lean_object* v_target_329_){
_start:
{
lean_object* v___x_330_; 
v___x_330_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5___redArg(v_i_327_, v_source_328_, v_target_329_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_331_, lean_object* v_x_332_, lean_object* v_x_333_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn_spec__3_spec__4_spec__5_spec__6___redArg(v_x_332_, v_x_333_);
return v___x_334_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_occursCheck___closed__0(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_335_ = lean_box(0);
v___x_336_ = lean_unsigned_to_nat(16u);
v___x_337_ = lean_mk_array(v___x_336_, v___x_335_);
return v___x_337_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_occursCheck___closed__1(void){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_338_ = lean_obj_once(&l_Lean_Meta_Sym_occursCheck___closed__0, &l_Lean_Meta_Sym_occursCheck___closed__0_once, _init_l_Lean_Meta_Sym_occursCheck___closed__0);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_340_, 0, v___x_339_);
lean_ctor_set(v___x_340_, 1, v___x_338_);
return v___x_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_occursCheck(lean_object* v_mvarId_341_, lean_object* v_e_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
uint8_t v___x_350_; 
v___x_350_ = l_Lean_Expr_hasExprMVar(v_e_342_);
if (v___x_350_ == 0)
{
uint8_t v___x_351_; uint8_t v_tag_352_; lean_object* v___x_353_; 
lean_dec_ref(v_e_342_);
v___x_351_ = 1;
v_tag_352_ = 0;
v___x_353_ = lean_box(v___x_351_);
struct lean_results_1 _res = {v___x_353_, v_tag_352_};
return _res;
}
else
{
uint8_t v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___y_357_; uint8_t v___y_358_; 
v___x_354_ = 0;
v___x_355_ = lean_obj_once(&l_Lean_Meta_Sym_occursCheck___closed__1, &l_Lean_Meta_Sym_occursCheck___closed__1_once, _init_l_Lean_Meta_Sym_occursCheck___closed__1);
v___x_356_ = lean_st_mk_ref(v___x_355_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_OccursCheck_0__Lean_Meta_Sym_occursIn(v_mvarId_341_, v_e_342_, v___x_356_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_359_ = lean_st_ref_get(v___x_356_);
lean_dec(v___x_356_);
lean_dec(v___x_359_);
v___x_360_ = lean_unbox(v___y_357_);
lean_dec(v___y_357_);
if (v___x_360_ == 0)
{
uint8_t v_tag_361_; lean_object* v___x_362_; 
v_tag_361_ = 0;
v___x_362_ = lean_box(v___x_350_);
struct lean_results_1 _res = {v___x_362_, v_tag_361_};
return _res;
}
else
{
uint8_t v_tag_363_; lean_object* v___x_364_; 
v_tag_363_ = 0;
v___x_364_ = lean_box(v___x_354_);
struct lean_results_1 _res = {v___x_364_, v_tag_363_};
return _res;
}
}
else
{
lean_dec(v___x_356_);
struct lean_results_1 _res = {v___y_357_, v___y_358_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_occursCheck___boxed(lean_object* v_mvarId_365_, lean_object* v_e_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_res_374_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_occursCheck(v_mvarId_365_, v_e_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v_a_372_);
lean_dec_ref(v_a_371_);
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec(v_mvarId_365_);
return v_res_374_;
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
