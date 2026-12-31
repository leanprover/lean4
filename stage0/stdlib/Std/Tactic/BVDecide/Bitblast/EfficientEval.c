// Lean compiler output
// Module: Std.Tactic.BVDecide.Bitblast.EfficientEval
// Imports: public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic import Init.System.IO import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr import Std.Data.HashMap.Basic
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
uint8_t l_Std_Tactic_BVDecide_BVExpr_Cache_instDecidableEqKey_decEq(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_BitVec_setWidth(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_replicate(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_shiftLeft(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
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
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
uint8_t l_Std_Tactic_BVDecide_Gate_eval(uint8_t, uint8_t, uint8_t);
lean_object* l_runST___redArg(lean_object*);
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__0;
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___boxed(lean_object*, lean_object*);
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__0, &l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__0_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0(lean_object* v_x_7_, lean_object* v_assign_8_, lean_object* v_00_u03c3_9_){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_11_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1);
v___x_12_ = lean_st_mk_ref(v___x_11_);
lean_inc(v___x_12_);
v___x_13_ = lean_apply_4(v_x_7_, lean_box(0), v_assign_8_, v___x_12_, lean_box(0));
v___x_14_ = lean_st_ref_get(v___x_12_);
lean_dec(v___x_12_);
lean_dec(v___x_14_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___boxed(lean_object* v_x_15_, lean_object* v_assign_16_, lean_object* v_00_u03c3_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0(v_x_15_, v_assign_16_, v_00_u03c3_17_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg(lean_object* v_assign_20_, lean_object* v_x_21_){
_start:
{
lean_object* v___f_22_; lean_object* v___x_23_; 
v___f_22_ = lean_alloc_closure((void*)(l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_22_, 0, v_x_21_);
lean_closure_set(v___f_22_, 1, v_assign_20_);
v___x_23_ = l_runST___redArg(v___f_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run(lean_object* v_00_u03b1_24_, lean_object* v_assign_25_, lean_object* v_x_26_){
_start:
{
lean_object* v___f_27_; lean_object* v___x_28_; 
v___f_27_ = lean_alloc_closure((void*)(l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_27_, 0, v_x_26_);
lean_closure_set(v___f_27_, 1, v_assign_25_);
v___x_28_ = l_runST___redArg(v___f_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5___redArg(lean_object* v_a_29_, lean_object* v_b_30_, lean_object* v_x_31_){
_start:
{
if (!lean_is_scalar(v_x_31_))
{
lean_object* v_key_32_; lean_object* v_value_33_; lean_object* v_tail_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_46_; 
v_key_32_ = lean_ctor_get(v_x_31_, 0);
v_value_33_ = lean_ctor_get(v_x_31_, 1);
v_tail_34_ = lean_ctor_get(v_x_31_, 2);
v_isSharedCheck_46_ = !lean_is_exclusive(v_x_31_);
if (v_isSharedCheck_46_ == 0)
{
v___x_36_ = v_x_31_;
v_isShared_37_ = v_isSharedCheck_46_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_tail_34_);
lean_inc(v_value_33_);
lean_inc(v_key_32_);
lean_dec(v_x_31_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_46_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
uint8_t v___x_38_; 
v___x_38_ = l_Std_Tactic_BVDecide_BVExpr_Cache_instDecidableEqKey_decEq(v_key_32_, v_a_29_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; lean_object* v___x_41_; 
v___x_39_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5___redArg(v_a_29_, v_b_30_, v_tail_34_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 2, v___x_39_);
v___x_41_ = v___x_36_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v_key_32_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v_value_33_);
lean_ctor_set(v_reuseFailAlloc_42_, 2, v___x_39_);
v___x_41_ = v_reuseFailAlloc_42_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
return v___x_41_;
}
}
else
{
lean_object* v___x_44_; 
lean_dec(v_value_33_);
lean_dec(v_key_32_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 1, v_b_30_);
lean_ctor_set(v___x_36_, 0, v_a_29_);
v___x_44_ = v___x_36_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_a_29_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v_b_30_);
lean_ctor_set(v_reuseFailAlloc_45_, 2, v_tail_34_);
v___x_44_ = v_reuseFailAlloc_45_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
return v___x_44_;
}
}
}
}
else
{
lean_dec(v_b_30_);
lean_dec_ref(v_a_29_);
return v_x_31_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg(lean_object* v_a_47_, lean_object* v_x_48_){
_start:
{
if (!lean_is_scalar(v_x_48_))
{
lean_object* v_key_50_; lean_object* v_tail_51_; uint8_t v___x_52_; 
v_key_50_ = lean_ctor_get(v_x_48_, 0);
v_tail_51_ = lean_ctor_get(v_x_48_, 2);
v___x_52_ = l_Std_Tactic_BVDecide_BVExpr_Cache_instDecidableEqKey_decEq(v_key_50_, v_a_47_);
if (v___x_52_ == 0)
{
v_x_48_ = v_tail_51_;
goto _start;
}
else
{
return v___x_52_;
}
}
else
{
uint8_t v___x_49_; 
v___x_49_ = 0;
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg___boxed(lean_object* v_a_54_, lean_object* v_x_55_){
_start:
{
uint8_t v_res_56_; lean_object* v_r_57_; 
v_res_56_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg(v_a_54_, v_x_55_);
lean_dec(v_x_55_);
lean_dec_ref(v_a_54_);
v_r_57_ = lean_box(v_res_56_);
return v_r_57_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_x_58_, lean_object* v_x_59_){
_start:
{
if (!lean_is_scalar(v_x_59_))
{
lean_object* v_key_60_; lean_object* v_value_61_; lean_object* v_tail_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_93_; 
v_key_60_ = lean_ctor_get(v_x_59_, 0);
v_value_61_ = lean_ctor_get(v_x_59_, 1);
v_tail_62_ = lean_ctor_get(v_x_59_, 2);
v_isSharedCheck_93_ = !lean_is_exclusive(v_x_59_);
if (v_isSharedCheck_93_ == 0)
{
v___x_64_ = v_x_59_;
v_isShared_65_ = v_isSharedCheck_93_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_tail_62_);
lean_inc(v_value_61_);
lean_inc(v_key_60_);
lean_dec(v_x_59_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_93_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v_expr_66_; lean_object* v___x_67_; uint64_t v___y_69_; 
v_expr_66_ = lean_ctor_get(v_key_60_, 1);
v___x_67_ = lean_array_get_size(v_x_58_);
switch(lean_ptr_tag(v_expr_66_))
{
case 0:
{
uint64_t v_hashCode_87_; 
v_hashCode_87_ = lean_ctor_get_uint64(v_expr_66_, sizeof(void*)*2);
v___y_69_ = v_hashCode_87_;
goto v___jp_68_;
}
case 1:
{
uint64_t v_hashCode_88_; 
v_hashCode_88_ = lean_ctor_get_uint64(v_expr_66_, sizeof(void*)*2);
v___y_69_ = v_hashCode_88_;
goto v___jp_68_;
}
case 3:
{
uint64_t v_hashCode_89_; 
v_hashCode_89_ = lean_ctor_get_uint64(v_expr_66_, sizeof(void*)*3);
v___y_69_ = v_hashCode_89_;
goto v___jp_68_;
}
case 4:
{
uint64_t v_hashCode_90_; 
v_hashCode_90_ = lean_ctor_get_uint64(v_expr_66_, sizeof(void*)*3);
v___y_69_ = v_hashCode_90_;
goto v___jp_68_;
}
case 5:
{
uint64_t v_hashCode_91_; 
v_hashCode_91_ = lean_ctor_get_uint64(v_expr_66_, sizeof(void*)*5);
v___y_69_ = v_hashCode_91_;
goto v___jp_68_;
}
default: 
{
uint64_t v_hashCode_92_; 
v_hashCode_92_ = lean_ctor_get_uint64(v_expr_66_, sizeof(void*)*4);
v___y_69_ = v_hashCode_92_;
goto v___jp_68_;
}
}
v___jp_68_:
{
uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v_fold_72_; uint64_t v___x_73_; uint64_t v___x_74_; uint64_t v___x_75_; size_t v___x_76_; size_t v___x_77_; size_t v___x_78_; size_t v___x_79_; size_t v___x_80_; lean_object* v___x_81_; lean_object* v___x_83_; 
v___x_70_ = 32ULL;
v___x_71_ = lean_uint64_shift_right(v___y_69_, v___x_70_);
v_fold_72_ = lean_uint64_xor(v___y_69_, v___x_71_);
v___x_73_ = 16ULL;
v___x_74_ = lean_uint64_shift_right(v_fold_72_, v___x_73_);
v___x_75_ = lean_uint64_xor(v_fold_72_, v___x_74_);
v___x_76_ = lean_uint64_to_usize(v___x_75_);
v___x_77_ = lean_usize_of_nat(v___x_67_);
v___x_78_ = ((size_t)1ULL);
v___x_79_ = lean_usize_sub(v___x_77_, v___x_78_);
v___x_80_ = lean_usize_land(v___x_76_, v___x_79_);
v___x_81_ = lean_array_uget_borrowed(v_x_58_, v___x_80_);
lean_inc(v___x_81_);
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 2, v___x_81_);
v___x_83_ = v___x_64_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_key_60_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v_value_61_);
lean_ctor_set(v_reuseFailAlloc_86_, 2, v___x_81_);
v___x_83_ = v_reuseFailAlloc_86_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
lean_object* v___x_84_; 
v___x_84_ = lean_array_uset(v_x_58_, v___x_80_, v___x_83_);
v_x_58_ = v___x_84_;
v_x_59_ = v_tail_62_;
goto _start;
}
}
}
}
else
{
return v_x_58_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5___redArg(lean_object* v_i_94_, lean_object* v_source_95_, lean_object* v_target_96_){
_start:
{
lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = lean_array_get_size(v_source_95_);
v___x_98_ = lean_nat_dec_lt(v_i_94_, v___x_97_);
if (v___x_98_ == 0)
{
lean_dec_ref(v_source_95_);
lean_dec(v_i_94_);
return v_target_96_;
}
else
{
lean_object* v_xs_99_; lean_object* v_es_100_; lean_object* v___x_101_; lean_object* v_source_102_; lean_object* v_target_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_xs_99_ = lean_ensure_exclusive_array(v_source_95_);
v_es_100_ = lean_array_fget_borrowed(v_xs_99_, v_i_94_);
v___x_101_ = lean_box(0);
v_source_102_ = lean_array_fset_exclusive_no_dec(v_xs_99_, v_i_94_, v___x_101_);
v_target_103_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5_spec__6___redArg(v_target_96_, v_es_100_);
v___x_104_ = lean_unsigned_to_nat(1u);
v___x_105_ = lean_nat_add(v_i_94_, v___x_104_);
lean_dec(v_i_94_);
v_i_94_ = v___x_105_;
v_source_95_ = v_source_102_;
v_target_96_ = v_target_103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4___redArg(lean_object* v_data_107_){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v_nbuckets_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_108_ = lean_array_get_size(v_data_107_);
v___x_109_ = lean_unsigned_to_nat(2u);
v_nbuckets_110_ = lean_nat_mul(v___x_108_, v___x_109_);
v___x_111_ = lean_unsigned_to_nat(0u);
v___x_112_ = lean_box(0);
v___x_113_ = lean_mk_array(v_nbuckets_110_, v___x_112_);
v___x_114_ = lean_array_propagate_mark(v_data_107_, v___x_113_);
v___x_115_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5___redArg(v___x_111_, v_data_107_, v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2___redArg(lean_object* v_m_116_, lean_object* v_a_117_, lean_object* v_b_118_){
_start:
{
lean_object* v_size_119_; lean_object* v_buckets_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_171_; 
v_size_119_ = lean_ctor_get(v_m_116_, 0);
v_buckets_120_ = lean_ctor_get(v_m_116_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v_m_116_);
if (v_isSharedCheck_171_ == 0)
{
v___x_122_ = v_m_116_;
v_isShared_123_ = v_isSharedCheck_171_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_buckets_120_);
lean_inc(v_size_119_);
lean_dec(v_m_116_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_171_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v_expr_124_; lean_object* v___x_125_; uint64_t v___y_127_; 
v_expr_124_ = lean_ctor_get(v_a_117_, 1);
v___x_125_ = lean_array_get_size(v_buckets_120_);
switch(lean_ptr_tag(v_expr_124_))
{
case 0:
{
uint64_t v_hashCode_165_; 
v_hashCode_165_ = lean_ctor_get_uint64(v_expr_124_, sizeof(void*)*2);
v___y_127_ = v_hashCode_165_;
goto v___jp_126_;
}
case 1:
{
uint64_t v_hashCode_166_; 
v_hashCode_166_ = lean_ctor_get_uint64(v_expr_124_, sizeof(void*)*2);
v___y_127_ = v_hashCode_166_;
goto v___jp_126_;
}
case 3:
{
uint64_t v_hashCode_167_; 
v_hashCode_167_ = lean_ctor_get_uint64(v_expr_124_, sizeof(void*)*3);
v___y_127_ = v_hashCode_167_;
goto v___jp_126_;
}
case 4:
{
uint64_t v_hashCode_168_; 
v_hashCode_168_ = lean_ctor_get_uint64(v_expr_124_, sizeof(void*)*3);
v___y_127_ = v_hashCode_168_;
goto v___jp_126_;
}
case 5:
{
uint64_t v_hashCode_169_; 
v_hashCode_169_ = lean_ctor_get_uint64(v_expr_124_, sizeof(void*)*5);
v___y_127_ = v_hashCode_169_;
goto v___jp_126_;
}
default: 
{
uint64_t v_hashCode_170_; 
v_hashCode_170_ = lean_ctor_get_uint64(v_expr_124_, sizeof(void*)*4);
v___y_127_ = v_hashCode_170_;
goto v___jp_126_;
}
}
v___jp_126_:
{
uint64_t v___x_128_; uint64_t v___x_129_; uint64_t v_fold_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v___x_133_; size_t v___x_134_; size_t v___x_135_; size_t v___x_136_; size_t v___x_137_; size_t v___x_138_; lean_object* v_bkt_139_; uint8_t v___x_140_; 
v___x_128_ = 32ULL;
v___x_129_ = lean_uint64_shift_right(v___y_127_, v___x_128_);
v_fold_130_ = lean_uint64_xor(v___y_127_, v___x_129_);
v___x_131_ = 16ULL;
v___x_132_ = lean_uint64_shift_right(v_fold_130_, v___x_131_);
v___x_133_ = lean_uint64_xor(v_fold_130_, v___x_132_);
v___x_134_ = lean_uint64_to_usize(v___x_133_);
v___x_135_ = lean_usize_of_nat(v___x_125_);
v___x_136_ = ((size_t)1ULL);
v___x_137_ = lean_usize_sub(v___x_135_, v___x_136_);
v___x_138_ = lean_usize_land(v___x_134_, v___x_137_);
v_bkt_139_ = lean_array_uget_borrowed(v_buckets_120_, v___x_138_);
v___x_140_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg(v_a_117_, v_bkt_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; lean_object* v_size_x27_142_; lean_object* v___x_143_; lean_object* v_buckets_x27_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_141_ = lean_unsigned_to_nat(1u);
v_size_x27_142_ = lean_nat_add(v_size_119_, v___x_141_);
lean_dec(v_size_119_);
lean_inc(v_bkt_139_);
v___x_143_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_143_, 0, v_a_117_);
lean_ctor_set(v___x_143_, 1, v_b_118_);
lean_ctor_set(v___x_143_, 2, v_bkt_139_);
v_buckets_x27_144_ = lean_array_uset(v_buckets_120_, v___x_138_, v___x_143_);
v___x_145_ = lean_unsigned_to_nat(4u);
v___x_146_ = lean_nat_mul(v_size_x27_142_, v___x_145_);
v___x_147_ = lean_unsigned_to_nat(3u);
v___x_148_ = lean_nat_div(v___x_146_, v___x_147_);
lean_dec(v___x_146_);
v___x_149_ = lean_array_get_size(v_buckets_x27_144_);
v___x_150_ = lean_nat_dec_le(v___x_148_, v___x_149_);
lean_dec(v___x_148_);
if (v___x_150_ == 0)
{
lean_object* v_val_151_; lean_object* v___x_153_; 
v_val_151_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4___redArg(v_buckets_x27_144_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v_val_151_);
lean_ctor_set(v___x_122_, 0, v_size_x27_142_);
v___x_153_ = v___x_122_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_size_x27_142_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_val_151_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
else
{
lean_object* v___x_156_; 
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v_buckets_x27_144_);
lean_ctor_set(v___x_122_, 0, v_size_x27_142_);
v___x_156_ = v___x_122_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v_size_x27_142_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v_buckets_x27_144_);
v___x_156_ = v_reuseFailAlloc_157_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
return v___x_156_;
}
}
}
else
{
lean_object* v___x_158_; lean_object* v_buckets_x27_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_163_; 
lean_inc(v_bkt_139_);
v___x_158_ = lean_box(0);
v_buckets_x27_159_ = lean_array_uset(v_buckets_120_, v___x_138_, v___x_158_);
v___x_160_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5___redArg(v_a_117_, v_b_118_, v_bkt_139_);
v___x_161_ = lean_array_uset(v_buckets_x27_159_, v___x_138_, v___x_160_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_161_);
v___x_163_ = v___x_122_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v_size_119_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg(lean_object* v_a_172_, lean_object* v_x_173_){
_start:
{
if (!lean_is_scalar(v_x_173_))
{
lean_object* v_key_175_; lean_object* v_value_176_; lean_object* v_tail_177_; uint8_t v___x_178_; 
v_key_175_ = lean_ctor_get(v_x_173_, 0);
v_value_176_ = lean_ctor_get(v_x_173_, 1);
v_tail_177_ = lean_ctor_get(v_x_173_, 2);
v___x_178_ = l_Std_Tactic_BVDecide_BVExpr_Cache_instDecidableEqKey_decEq(v_key_175_, v_a_172_);
if (v___x_178_ == 0)
{
v_x_173_ = v_tail_177_;
goto _start;
}
else
{
lean_object* v___x_180_; 
lean_inc(v_value_176_);
v___x_180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_180_, 0, v_value_176_);
return v___x_180_;
}
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_box(0);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg___boxed(lean_object* v_a_181_, lean_object* v_x_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg(v_a_181_, v_x_182_);
lean_dec(v_x_182_);
lean_dec_ref(v_a_181_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg(lean_object* v_m_184_, lean_object* v_a_185_){
_start:
{
lean_object* v_buckets_186_; lean_object* v_expr_187_; lean_object* v___x_188_; uint64_t v___y_190_; 
v_buckets_186_ = lean_ctor_get(v_m_184_, 1);
v_expr_187_ = lean_ctor_get(v_a_185_, 1);
v___x_188_ = lean_array_get_size(v_buckets_186_);
switch(lean_ptr_tag(v_expr_187_))
{
case 0:
{
uint64_t v_hashCode_204_; 
v_hashCode_204_ = lean_ctor_get_uint64(v_expr_187_, sizeof(void*)*2);
v___y_190_ = v_hashCode_204_;
goto v___jp_189_;
}
case 1:
{
uint64_t v_hashCode_205_; 
v_hashCode_205_ = lean_ctor_get_uint64(v_expr_187_, sizeof(void*)*2);
v___y_190_ = v_hashCode_205_;
goto v___jp_189_;
}
case 3:
{
uint64_t v_hashCode_206_; 
v_hashCode_206_ = lean_ctor_get_uint64(v_expr_187_, sizeof(void*)*3);
v___y_190_ = v_hashCode_206_;
goto v___jp_189_;
}
case 4:
{
uint64_t v_hashCode_207_; 
v_hashCode_207_ = lean_ctor_get_uint64(v_expr_187_, sizeof(void*)*3);
v___y_190_ = v_hashCode_207_;
goto v___jp_189_;
}
case 5:
{
uint64_t v_hashCode_208_; 
v_hashCode_208_ = lean_ctor_get_uint64(v_expr_187_, sizeof(void*)*5);
v___y_190_ = v_hashCode_208_;
goto v___jp_189_;
}
default: 
{
uint64_t v_hashCode_209_; 
v_hashCode_209_ = lean_ctor_get_uint64(v_expr_187_, sizeof(void*)*4);
v___y_190_ = v_hashCode_209_;
goto v___jp_189_;
}
}
v___jp_189_:
{
uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v_fold_193_; uint64_t v___x_194_; uint64_t v___x_195_; uint64_t v___x_196_; size_t v___x_197_; size_t v___x_198_; size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_191_ = 32ULL;
v___x_192_ = lean_uint64_shift_right(v___y_190_, v___x_191_);
v_fold_193_ = lean_uint64_xor(v___y_190_, v___x_192_);
v___x_194_ = 16ULL;
v___x_195_ = lean_uint64_shift_right(v_fold_193_, v___x_194_);
v___x_196_ = lean_uint64_xor(v_fold_193_, v___x_195_);
v___x_197_ = lean_uint64_to_usize(v___x_196_);
v___x_198_ = lean_usize_of_nat(v___x_188_);
v___x_199_ = ((size_t)1ULL);
v___x_200_ = lean_usize_sub(v___x_198_, v___x_199_);
v___x_201_ = lean_usize_land(v___x_197_, v___x_200_);
v___x_202_ = lean_array_uget_borrowed(v_buckets_186_, v___x_201_);
v___x_203_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg(v_a_185_, v___x_202_);
return v___x_203_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg___boxed(lean_object* v_m_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg(v_m_210_, v_a_211_);
lean_dec_ref(v_a_211_);
lean_dec_ref(v_m_210_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg(lean_object* v_w_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
switch(lean_ptr_tag(v_a_214_))
{
case 0:
{
lean_object* v_idx_218_; lean_object* v___x_219_; lean_object* v_w_220_; lean_object* v_bv_221_; uint8_t v___x_222_; 
v_idx_218_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_idx_218_);
lean_dec_ref_known(v_a_214_, 2);
lean_inc_ref(v_a_215_);
v___x_219_ = lean_apply_1(v_a_215_, v_idx_218_);
v_w_220_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_w_220_);
v_bv_221_ = lean_ctor_get(v___x_219_, 1);
lean_inc(v_bv_221_);
lean_dec_ref(v___x_219_);
v___x_222_ = lean_nat_dec_eq(v_w_220_, v_w_213_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; 
v___x_223_ = l_BitVec_setWidth(v_w_220_, v_w_213_, v_bv_221_);
lean_dec(v_bv_221_);
lean_dec(v_w_213_);
lean_dec(v_w_220_);
return v___x_223_;
}
else
{
lean_dec(v_w_220_);
lean_dec(v_w_213_);
return v_bv_221_;
}
}
case 1:
{
lean_object* v_val_224_; 
lean_dec(v_w_213_);
v_val_224_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_val_224_);
lean_dec_ref_known(v_a_214_, 2);
return v_val_224_;
}
case 2:
{
lean_object* v_w_225_; lean_object* v_start_226_; lean_object* v_expr_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v_w_225_ = lean_ctor_get(v_a_214_, 0);
lean_inc(v_w_225_);
v_start_226_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_start_226_);
v_expr_227_ = lean_ctor_get(v_a_214_, 3);
lean_inc_ref(v_expr_227_);
lean_dec_ref_known(v_a_214_, 4);
v___x_228_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_225_, v_expr_227_, v_a_215_, v_a_216_);
v___x_229_ = l_BitVec_extractLsb_x27___redArg(v_start_226_, v_w_213_, v___x_228_);
lean_dec(v___x_228_);
lean_dec(v_w_213_);
lean_dec(v_start_226_);
return v___x_229_;
}
case 3:
{
lean_object* v_lhs_230_; uint8_t v_op_231_; lean_object* v_rhs_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v_lhs_230_ = lean_ctor_get(v_a_214_, 1);
lean_inc_ref(v_lhs_230_);
v_op_231_ = lean_ctor_get_uint8(v_a_214_, sizeof(void*)*3 + 8);
v_rhs_232_ = lean_ctor_get(v_a_214_, 2);
lean_inc_ref(v_rhs_232_);
lean_dec_ref_known(v_a_214_, 3);
lean_inc_n(v_w_213_, 2);
v___x_233_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_213_, v_lhs_230_, v_a_215_, v_a_216_);
v___x_234_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_213_, v_rhs_232_, v_a_215_, v_a_216_);
v___x_235_ = l_Std_Tactic_BVDecide_BVBinOp_eval(v_w_213_, v_op_231_, v___x_233_, v___x_234_);
lean_dec(v___x_234_);
lean_dec(v___x_233_);
lean_dec(v_w_213_);
return v___x_235_;
}
case 4:
{
lean_object* v_op_236_; lean_object* v_operand_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v_op_236_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_op_236_);
v_operand_237_ = lean_ctor_get(v_a_214_, 2);
lean_inc_ref(v_operand_237_);
lean_dec_ref_known(v_a_214_, 3);
lean_inc(v_w_213_);
v___x_238_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_213_, v_operand_237_, v_a_215_, v_a_216_);
v___x_239_ = l_Std_Tactic_BVDecide_BVUnOp_eval(v_w_213_, v_op_236_, v___x_238_);
lean_dec(v_op_236_);
return v___x_239_;
}
case 5:
{
lean_object* v_l_240_; lean_object* v_r_241_; lean_object* v_lhs_242_; lean_object* v_rhs_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
lean_dec(v_w_213_);
v_l_240_ = lean_ctor_get(v_a_214_, 0);
lean_inc(v_l_240_);
v_r_241_ = lean_ctor_get(v_a_214_, 1);
lean_inc_n(v_r_241_, 2);
v_lhs_242_ = lean_ctor_get(v_a_214_, 3);
lean_inc_ref(v_lhs_242_);
v_rhs_243_ = lean_ctor_get(v_a_214_, 4);
lean_inc_ref(v_rhs_243_);
lean_dec_ref_known(v_a_214_, 5);
v___x_244_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_l_240_, v_lhs_242_, v_a_215_, v_a_216_);
v___x_245_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_r_241_, v_rhs_243_, v_a_215_, v_a_216_);
v___x_246_ = l_BitVec_append___redArg(v_r_241_, v___x_244_, v___x_245_);
lean_dec(v___x_245_);
lean_dec(v___x_244_);
lean_dec(v_r_241_);
return v___x_246_;
}
case 6:
{
lean_object* v_w_247_; lean_object* v_n_248_; lean_object* v_expr_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
lean_dec(v_w_213_);
v_w_247_ = lean_ctor_get(v_a_214_, 0);
lean_inc_n(v_w_247_, 2);
v_n_248_ = lean_ctor_get(v_a_214_, 2);
lean_inc(v_n_248_);
v_expr_249_ = lean_ctor_get(v_a_214_, 3);
lean_inc_ref(v_expr_249_);
lean_dec_ref_known(v_a_214_, 4);
v___x_250_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_247_, v_expr_249_, v_a_215_, v_a_216_);
v___x_251_ = l_BitVec_replicate(v_w_247_, v_n_248_, v___x_250_);
lean_dec(v___x_250_);
lean_dec(v_n_248_);
lean_dec(v_w_247_);
return v___x_251_;
}
case 7:
{
lean_object* v_n_252_; lean_object* v_lhs_253_; lean_object* v_rhs_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v_n_252_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_n_252_);
v_lhs_253_ = lean_ctor_get(v_a_214_, 2);
lean_inc_ref(v_lhs_253_);
v_rhs_254_ = lean_ctor_get(v_a_214_, 3);
lean_inc_ref(v_rhs_254_);
lean_dec_ref_known(v_a_214_, 4);
lean_inc(v_w_213_);
v___x_255_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_213_, v_lhs_253_, v_a_215_, v_a_216_);
v___x_256_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_n_252_, v_rhs_254_, v_a_215_, v_a_216_);
v___x_257_ = l_BitVec_shiftLeft(v_w_213_, v___x_255_, v___x_256_);
lean_dec(v___x_256_);
lean_dec(v___x_255_);
lean_dec(v_w_213_);
return v___x_257_;
}
case 8:
{
lean_object* v_n_258_; lean_object* v_lhs_259_; lean_object* v_rhs_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v_n_258_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_n_258_);
v_lhs_259_ = lean_ctor_get(v_a_214_, 2);
lean_inc_ref(v_lhs_259_);
v_rhs_260_ = lean_ctor_get(v_a_214_, 3);
lean_inc_ref(v_rhs_260_);
lean_dec_ref_known(v_a_214_, 4);
v___x_261_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_213_, v_lhs_259_, v_a_215_, v_a_216_);
v___x_262_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_n_258_, v_rhs_260_, v_a_215_, v_a_216_);
v___x_263_ = lean_nat_shiftr(v___x_261_, v___x_262_);
lean_dec(v___x_262_);
lean_dec(v___x_261_);
return v___x_263_;
}
case 9:
{
lean_object* v_n_264_; lean_object* v_lhs_265_; lean_object* v_rhs_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v_n_264_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_n_264_);
v_lhs_265_ = lean_ctor_get(v_a_214_, 2);
lean_inc_ref(v_lhs_265_);
v_rhs_266_ = lean_ctor_get(v_a_214_, 3);
lean_inc_ref(v_rhs_266_);
lean_dec_ref_known(v_a_214_, 4);
lean_inc(v_w_213_);
v___x_267_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_213_, v_lhs_265_, v_a_215_, v_a_216_);
v___x_268_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_n_264_, v_rhs_266_, v_a_215_, v_a_216_);
v___x_269_ = l_BitVec_sshiftRight(v_w_213_, v___x_267_, v___x_268_);
lean_dec(v___x_268_);
lean_dec(v_w_213_);
return v___x_269_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(lean_object* v_w_270_, lean_object* v_expr_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_key_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
lean_inc_ref(v_expr_271_);
lean_inc(v_w_270_);
v_key_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_275_, 0, v_w_270_);
lean_ctor_set(v_key_275_, 1, v_expr_271_);
v___x_276_ = lean_st_ref_get(v_a_273_);
v___x_277_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg(v___x_276_, v_key_275_);
lean_dec(v___x_276_);
if (lean_obj_tag(v___x_277_) == 1)
{
lean_object* v_val_278_; 
lean_dec_ref_known(v_key_275_, 2);
lean_dec_ref(v_expr_271_);
lean_dec(v_w_270_);
v_val_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_val_278_);
lean_dec_ref_known(v___x_277_, 1);
return v_val_278_;
}
else
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
lean_dec(v___x_277_);
v___x_279_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg(v_w_270_, v_expr_271_, v_a_272_, v_a_273_);
v___x_280_ = lean_st_ref_take(v_a_273_);
lean_inc(v___x_279_);
v___x_281_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2___redArg(v___x_280_, v_key_275_, v___x_279_);
v___x_282_ = lean_st_ref_put(v_a_273_, v___x_281_);
return v___x_279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg___boxed(lean_object* v_w_283_, lean_object* v_expr_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
v_res_288_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_283_, v_expr_284_, v_a_285_, v_a_286_);
lean_dec(v_a_286_);
lean_dec_ref(v_a_285_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg___boxed(lean_object* v_w_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg(v_w_289_, v_a_290_, v_a_291_, v_a_292_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go(lean_object* v_00_u03c3_295_, lean_object* v_w_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___redArg(v_w_296_, v_a_297_, v_a_298_, v_a_299_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go___boxed(lean_object* v_00_u03c3_302_, lean_object* v_w_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_go(v_00_u03c3_302_, v_w_303_, v_a_304_, v_a_305_, v_a_306_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM(lean_object* v_w_309_, lean_object* v_00_u03c3_310_, lean_object* v_expr_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_309_, v_expr_311_, v_a_312_, v_a_313_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___boxed(lean_object* v_w_316_, lean_object* v_00_u03c3_317_, lean_object* v_expr_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM(v_w_316_, v_00_u03c3_317_, v_expr_318_, v_a_319_, v_a_320_);
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1(lean_object* v_00_u03b2_323_, lean_object* v_inst_324_, lean_object* v_m_325_, lean_object* v_a_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___redArg(v_m_325_, v_a_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1___boxed(lean_object* v_00_u03b2_328_, lean_object* v_inst_329_, lean_object* v_m_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1(v_00_u03b2_328_, v_inst_329_, v_m_330_, v_a_331_);
lean_dec_ref(v_a_331_);
lean_dec_ref(v_m_330_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2(lean_object* v_00_u03b2_333_, lean_object* v_m_334_, lean_object* v_a_335_, lean_object* v_b_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2___redArg(v_m_334_, v_a_335_, v_b_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1(lean_object* v_00_u03b2_338_, lean_object* v_inst_339_, lean_object* v_a_340_, lean_object* v_x_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___redArg(v_a_340_, v_x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1___boxed(lean_object* v_00_u03b2_343_, lean_object* v_inst_344_, lean_object* v_a_345_, lean_object* v_x_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___at___00Std_DHashMap_Internal_Raw_u2080_get_x3f___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__1_spec__1(v_00_u03b2_343_, v_inst_344_, v_a_345_, v_x_346_);
lean_dec(v_x_346_);
lean_dec_ref(v_a_345_);
return v_res_347_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3(lean_object* v_00_u03b2_348_, lean_object* v_a_349_, lean_object* v_x_350_){
_start:
{
uint8_t v___x_351_; 
v___x_351_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___redArg(v_a_349_, v_x_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3___boxed(lean_object* v_00_u03b2_352_, lean_object* v_a_353_, lean_object* v_x_354_){
_start:
{
uint8_t v_res_355_; lean_object* v_r_356_; 
v_res_355_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__3(v_00_u03b2_352_, v_a_353_, v_x_354_);
lean_dec(v_x_354_);
lean_dec_ref(v_a_353_);
v_r_356_ = lean_box(v_res_355_);
return v_r_356_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4(lean_object* v_00_u03b2_357_, lean_object* v_data_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4___redArg(v_data_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5(lean_object* v_00_u03b2_360_, lean_object* v_a_361_, lean_object* v_b_362_, lean_object* v_x_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__5___redArg(v_a_361_, v_b_362_, v_x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_365_, lean_object* v_i_366_, lean_object* v_source_367_, lean_object* v_target_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5___redArg(v_i_366_, v_source_367_, v_target_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_370_, lean_object* v_x_371_, lean_object* v_x_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM_spec__2_spec__4_spec__5_spec__6___redArg(v_x_371_, v_x_372_);
return v___x_373_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg(lean_object* v_expr_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
if (lean_ptr_tag(v_expr_374_) == 0)
{
lean_object* v_w_378_; lean_object* v_lhs_379_; uint8_t v_op_380_; lean_object* v_rhs_381_; lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v_w_378_ = lean_ctor_get(v_expr_374_, 0);
lean_inc_n(v_w_378_, 2);
v_lhs_379_ = lean_ctor_get(v_expr_374_, 1);
lean_inc_ref(v_lhs_379_);
v_op_380_ = lean_ctor_get_uint8(v_expr_374_, sizeof(void*)*3);
v_rhs_381_ = lean_ctor_get(v_expr_374_, 2);
lean_inc_ref(v_rhs_381_);
lean_dec_ref_known(v_expr_374_, 3);
v___x_382_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_378_, v_lhs_379_, v_a_375_, v_a_376_);
v___x_383_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_378_, v_rhs_381_, v_a_375_, v_a_376_);
v___x_384_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_op_380_, v___x_382_, v___x_383_);
lean_dec(v___x_383_);
lean_dec(v___x_382_);
return v___x_384_;
}
else
{
lean_object* v_w_385_; lean_object* v_expr_386_; lean_object* v_idx_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v_w_385_ = lean_ctor_get(v_expr_374_, 0);
lean_inc(v_w_385_);
v_expr_386_ = lean_ctor_get(v_expr_374_, 1);
lean_inc_ref(v_expr_386_);
v_idx_387_ = lean_ctor_get(v_expr_374_, 2);
lean_inc(v_idx_387_);
lean_dec_ref_known(v_expr_374_, 3);
v___x_388_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_385_, v_expr_386_, v_a_375_, v_a_376_);
v___x_389_ = l_Nat_testBit(v___x_388_, v_idx_387_);
lean_dec(v_idx_387_);
lean_dec(v___x_388_);
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg___boxed(lean_object* v_expr_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
uint8_t v_res_394_; lean_object* v_r_395_; 
v_res_394_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg(v_expr_390_, v_a_391_, v_a_392_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
v_r_395_ = lean_box(v_res_394_);
return v_r_395_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM(lean_object* v_00_u03c3_396_, lean_object* v_expr_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
uint8_t v___x_401_; 
v___x_401_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg(v_expr_397_, v_a_398_, v_a_399_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___boxed(lean_object* v_00_u03c3_402_, lean_object* v_expr_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
uint8_t v_res_407_; lean_object* v_r_408_; 
v_res_407_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM(v_00_u03c3_402_, v_expr_403_, v_a_404_, v_a_405_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
v_r_408_ = lean_box(v_res_407_);
return v_r_408_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(lean_object* v_expr_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
switch(lean_ptr_tag(v_expr_409_))
{
case 0:
{
lean_object* v_a_413_; uint8_t v___x_414_; 
v_a_413_ = lean_ctor_get(v_expr_409_, 0);
lean_inc_ref(v_a_413_);
lean_dec_ref_known(v_expr_409_, 1);
v___x_414_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg(v_a_413_, v_a_410_, v_a_411_);
return v___x_414_;
}
case 1:
{
uint8_t v_a_415_; 
v_a_415_ = lean_ctor_get_uint8(v_expr_409_, 8);
lean_dec_ref_known(v_expr_409_, 0);
return v_a_415_;
}
case 2:
{
lean_object* v_a_416_; uint8_t v___x_417_; 
v_a_416_ = lean_ctor_get(v_expr_409_, 0);
lean_inc_ref(v_a_416_);
lean_dec_ref_known(v_expr_409_, 1);
v___x_417_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_a_416_, v_a_410_, v_a_411_);
if (v___x_417_ == 0)
{
uint8_t v___x_418_; 
v___x_418_ = 1;
return v___x_418_;
}
else
{
uint8_t v___x_419_; 
v___x_419_ = 0;
return v___x_419_;
}
}
case 3:
{
uint8_t v_a_420_; lean_object* v_a_421_; lean_object* v_a_422_; uint8_t v___x_423_; uint8_t v___x_424_; uint8_t v___x_425_; 
v_a_420_ = lean_ctor_get_uint8(v_expr_409_, sizeof(void*)*2 + 8);
v_a_421_ = lean_ctor_get(v_expr_409_, 0);
lean_inc_ref(v_a_421_);
v_a_422_ = lean_ctor_get(v_expr_409_, 1);
lean_inc_ref(v_a_422_);
lean_dec_ref_known(v_expr_409_, 2);
v___x_423_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_a_421_, v_a_410_, v_a_411_);
v___x_424_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_a_422_, v_a_410_, v_a_411_);
v___x_425_ = l_Std_Tactic_BVDecide_Gate_eval(v_a_420_, v___x_423_, v___x_424_);
return v___x_425_;
}
case 4:
{
lean_object* v_a_426_; lean_object* v_a_427_; lean_object* v_a_428_; uint8_t v___x_429_; 
v_a_426_ = lean_ctor_get(v_expr_409_, 0);
lean_inc_ref(v_a_426_);
v_a_427_ = lean_ctor_get(v_expr_409_, 1);
lean_inc_ref(v_a_427_);
v_a_428_ = lean_ctor_get(v_expr_409_, 2);
lean_inc_ref(v_a_428_);
lean_dec_ref_known(v_expr_409_, 3);
v___x_429_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_a_426_, v_a_410_, v_a_411_);
if (v___x_429_ == 0)
{
lean_dec_ref(v_a_427_);
v_expr_409_ = v_a_428_;
goto _start;
}
else
{
lean_dec_ref(v_a_428_);
v_expr_409_ = v_a_427_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg___boxed(lean_object* v_expr_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
uint8_t v_res_436_; lean_object* v_r_437_; 
v_res_436_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_expr_432_, v_a_433_, v_a_434_);
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
v_r_437_ = lean_box(v_res_436_);
return v_r_437_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM(lean_object* v_00_u03c3_438_, lean_object* v_expr_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
uint8_t v___x_443_; 
v___x_443_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_expr_439_, v_a_440_, v_a_441_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___boxed(lean_object* v_00_u03c3_444_, lean_object* v_expr_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
uint8_t v_res_449_; lean_object* v_r_450_; 
v_res_449_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM(v_00_u03c3_444_, v_expr_445_, v_a_446_, v_a_447_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
v_r_450_ = lean_box(v_res_449_);
return v_r_450_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient___lam__0(lean_object* v_w_451_, lean_object* v_expr_452_, lean_object* v_assign_453_, lean_object* v_00_u03c3_454_){
_start:
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_456_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1);
v___x_457_ = lean_st_mk_ref(v___x_456_);
v___x_458_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficientM___redArg(v_w_451_, v_expr_452_, v_assign_453_, v___x_457_);
v___x_459_ = lean_st_ref_get(v___x_457_);
lean_dec(v___x_457_);
lean_dec(v___x_459_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient___lam__0___boxed(lean_object* v_w_460_, lean_object* v_expr_461_, lean_object* v_assign_462_, lean_object* v_00_u03c3_463_, lean_object* v___y_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient___lam__0(v_w_460_, v_expr_461_, v_assign_462_, v_00_u03c3_463_);
lean_dec_ref(v_assign_462_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient(lean_object* v_w_466_, lean_object* v_assign_467_, lean_object* v_expr_468_){
_start:
{
lean_object* v___f_469_; lean_object* v___x_470_; 
v___f_469_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_EfficientEval_BVExpr_evalEfficient___lam__0___boxed), 5, 3);
lean_closure_set(v___f_469_, 0, v_w_466_);
lean_closure_set(v___f_469_, 1, v_expr_468_);
lean_closure_set(v___f_469_, 2, v_assign_467_);
v___x_470_ = l_runST___redArg(v___f_469_);
return v___x_470_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___lam__0(lean_object* v_expr_471_, lean_object* v_assign_472_, lean_object* v_00_u03c3_473_){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; lean_object* v___x_478_; 
v___x_475_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1);
v___x_476_ = lean_st_mk_ref(v___x_475_);
v___x_477_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficientM___redArg(v_expr_471_, v_assign_472_, v___x_476_);
v___x_478_ = lean_st_ref_get(v___x_476_);
lean_dec(v___x_476_);
lean_dec(v___x_478_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___lam__0___boxed(lean_object* v_expr_479_, lean_object* v_assign_480_, lean_object* v_00_u03c3_481_, lean_object* v___y_482_){
_start:
{
uint8_t v_res_483_; lean_object* v_r_484_; 
v_res_483_ = l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___lam__0(v_expr_479_, v_assign_480_, v_00_u03c3_481_);
lean_dec_ref(v_assign_480_);
v_r_484_ = lean_box(v_res_483_);
return v_r_484_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient(lean_object* v_assign_485_, lean_object* v_expr_486_){
_start:
{
lean_object* v___f_487_; lean_object* v___x_488_; uint8_t v___x_489_; 
v___f_487_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___lam__0___boxed), 4, 2);
lean_closure_set(v___f_487_, 0, v_expr_486_);
lean_closure_set(v___f_487_, 1, v_assign_485_);
v___x_488_ = l_runST___redArg(v___f_487_);
v___x_489_ = lean_unbox(v___x_488_);
lean_dec(v___x_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient___boxed(lean_object* v_assign_490_, lean_object* v_expr_491_){
_start:
{
uint8_t v_res_492_; lean_object* v_r_493_; 
v_res_492_ = l_Std_Tactic_BVDecide_EfficientEval_BVPred_evalEfficient(v_assign_490_, v_expr_491_);
v_r_493_ = lean_box(v_res_492_);
return v_r_493_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___lam__0(lean_object* v_expr_494_, lean_object* v_assign_495_, lean_object* v_00_u03c3_496_){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; lean_object* v___x_501_; 
v___x_498_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_EvalM_run___redArg___lam__0___closed__1);
v___x_499_ = lean_st_mk_ref(v___x_498_);
v___x_500_ = l___private_Std_Tactic_BVDecide_Bitblast_EfficientEval_0__Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficientM___redArg(v_expr_494_, v_assign_495_, v___x_499_);
v___x_501_ = lean_st_ref_get(v___x_499_);
lean_dec(v___x_499_);
lean_dec(v___x_501_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___lam__0___boxed(lean_object* v_expr_502_, lean_object* v_assign_503_, lean_object* v_00_u03c3_504_, lean_object* v___y_505_){
_start:
{
uint8_t v_res_506_; lean_object* v_r_507_; 
v_res_506_ = l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___lam__0(v_expr_502_, v_assign_503_, v_00_u03c3_504_);
lean_dec_ref(v_assign_503_);
v_r_507_ = lean_box(v_res_506_);
return v_r_507_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient(lean_object* v_assign_508_, lean_object* v_expr_509_){
_start:
{
lean_object* v___f_510_; lean_object* v___x_511_; uint8_t v___x_512_; 
v___f_510_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___lam__0___boxed), 4, 2);
lean_closure_set(v___f_510_, 0, v_expr_509_);
lean_closure_set(v___f_510_, 1, v_assign_508_);
v___x_511_ = l_runST___redArg(v___f_510_);
v___x_512_ = lean_unbox(v___x_511_);
lean_dec(v___x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient___boxed(lean_object* v_assign_513_, lean_object* v_expr_514_){
_start:
{
uint8_t v_res_515_; lean_object* v_r_516_; 
v_res_515_ = l_Std_Tactic_BVDecide_EfficientEval_BVLogicalExpr_evalEfficient(v_assign_513_, v_expr_514_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_EfficientEval(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Tactic_BVDecide_Bitblast_EfficientEval(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Tactic_BVDecide_Bitblast_EfficientEval(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_EfficientEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Tactic_BVDecide_Bitblast_EfficientEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Tactic_BVDecide_Bitblast_EfficientEval(builtin);
}
#ifdef __cplusplus
}
#endif
