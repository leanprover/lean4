// Lean compiler output
// Module: Std.Tactic.BVDecide.Bitblast.Substitute
// Imports: public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic public import Init.System.ST public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Expr public import Std.Data.HashMap.Basic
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
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashableKey___lam__0___boxed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_Cache_instDecidableEqKey___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_var___override(lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_const___override(lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_extract___override(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_un___override(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_replicate(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_shiftLeft(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_runST___redArg(lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed(lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(lean_object*);
uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(uint8_t);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(lean_object*);
uint8_t l_Std_Tactic_BVDecide_Gate_eval(uint8_t, uint8_t, uint8_t);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadST___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__0;
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__1;
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVExpr_instHashableKey___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__0 = (const lean_object*)&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__0_value;
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0;
static lean_once_cell_t l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkGate(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkGate___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__0 = (const lean_object*)&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__0_value;
static const lean_closure_object l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__1 = (const lean_object*)&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__1_value;
static const lean_closure_object l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instBEqOfDecidableEq___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__1_value)} };
static const lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__2 = (const lean_object*)&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__0;
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__1;
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__2;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__0, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__0_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__1);
v___x_8_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
lean_ctor_set(v___x_8_, 1, v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0(lean_object* v_x_9_, lean_object* v_subst_10_, lean_object* v_00_u03c3_11_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_13_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2);
v___x_14_ = lean_st_mk_ref(v___x_13_);
lean_inc(v___x_14_);
v___x_15_ = lean_apply_4(v_x_9_, lean_box(0), v_subst_10_, v___x_14_, lean_box(0));
v___x_16_ = lean_st_ref_get(v___x_14_);
lean_dec(v___x_14_);
lean_dec(v___x_16_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___boxed(lean_object* v_x_17_, lean_object* v_subst_18_, lean_object* v_00_u03c3_19_, lean_object* v___y_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0(v_x_17_, v_subst_18_, v_00_u03c3_19_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg(lean_object* v_subst_22_, lean_object* v_x_23_){
_start:
{
lean_object* v___f_24_; lean_object* v___x_25_; 
v___f_24_ = lean_alloc_closure((void*)(l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_24_, 0, v_x_23_);
lean_closure_set(v___f_24_, 1, v_subst_22_);
v___x_25_ = l_runST___redArg(v___f_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run(lean_object* v_00_u03b1_26_, lean_object* v_00_u03b2_27_, lean_object* v_subst_28_, lean_object* v_x_29_){
_start:
{
lean_object* v___f_30_; lean_object* v___x_31_; 
v___f_30_ = lean_alloc_closure((void*)(l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_30_, 0, v_x_29_);
lean_closure_set(v___f_30_, 1, v_subst_28_);
v___x_31_ = l_runST___redArg(v___f_30_);
return v___x_31_;
}
}
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__1(void){
_start:
{
lean_object* v___x_33_; lean_object* v___f_34_; 
v___x_33_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_BVExpr_Cache_instDecidableEqKey___boxed), 2, 0);
v___f_34_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_34_, 0, v___x_33_);
return v___f_34_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg(lean_object* v_inst_35_, lean_object* v_w_36_, lean_object* v_expr_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
switch(lean_obj_tag(v_expr_37_))
{
case 0:
{
lean_object* v_idx_41_; lean_object* v_bvAtom_42_; lean_object* v___x_43_; 
v_idx_41_ = lean_ctor_get(v_expr_37_, 1);
lean_inc_n(v_idx_41_, 2);
lean_dec_ref_known(v_expr_37_, 2);
v_bvAtom_42_ = lean_ctor_get(v_inst_35_, 0);
lean_inc_ref(v_bvAtom_42_);
lean_inc(v_w_36_);
lean_inc(v_a_38_);
v___x_43_ = lean_apply_3(v_bvAtom_42_, v_a_38_, v_w_36_, v_idx_41_);
if (lean_obj_tag(v___x_43_) == 0)
{
lean_object* v___x_44_; 
lean_dec_ref(v_inst_35_);
v___x_44_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_41_);
return v___x_44_;
}
else
{
lean_object* v_val_45_; lean_object* v___x_46_; 
lean_dec(v_idx_41_);
v_val_45_ = lean_ctor_get(v___x_43_, 0);
lean_inc(v_val_45_);
lean_dec_ref_known(v___x_43_, 1);
v___x_46_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_val_45_, v_a_38_, v_a_39_);
return v___x_46_;
}
}
case 1:
{
lean_object* v_val_47_; lean_object* v___x_48_; 
lean_dec_ref(v_inst_35_);
v_val_47_ = lean_ctor_get(v_expr_37_, 1);
lean_inc(v_val_47_);
lean_dec_ref_known(v_expr_37_, 2);
v___x_48_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_47_);
return v___x_48_;
}
case 2:
{
lean_object* v_w_49_; lean_object* v_start_50_; lean_object* v_expr_51_; lean_object* v_expr_53_; lean_object* v___x_55_; 
v_w_49_ = lean_ctor_get(v_expr_37_, 0);
lean_inc_n(v_w_49_, 2);
v_start_50_ = lean_ctor_get(v_expr_37_, 1);
lean_inc(v_start_50_);
v_expr_51_ = lean_ctor_get(v_expr_37_, 3);
lean_inc_ref(v_expr_51_);
lean_dec_ref_known(v_expr_37_, 4);
v___x_55_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_49_, v_expr_51_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_55_))
{
case 0:
{
lean_object* v_idx_56_; lean_object* v___x_57_; 
v_idx_56_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_idx_56_);
lean_dec_ref_known(v___x_55_, 2);
lean_inc(v_w_49_);
v___x_57_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_49_, v_idx_56_);
v_expr_53_ = v___x_57_;
goto v___jp_52_;
}
case 1:
{
lean_object* v_val_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
lean_dec(v_w_49_);
v_val_58_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_val_58_);
lean_dec_ref_known(v___x_55_, 2);
v___x_59_ = l_BitVec_extractLsb_x27___redArg(v_start_50_, v_w_36_, v_val_58_);
lean_dec(v_val_58_);
lean_dec(v_start_50_);
v___x_60_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_59_);
return v___x_60_;
}
case 2:
{
lean_object* v_w_61_; lean_object* v_start_62_; lean_object* v_expr_63_; lean_object* v___x_64_; 
v_w_61_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_w_61_);
v_start_62_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_start_62_);
v_expr_63_ = lean_ctor_get(v___x_55_, 3);
lean_inc_ref(v_expr_63_);
lean_dec_ref_known(v___x_55_, 4);
lean_inc(v_w_49_);
v___x_64_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_61_, v_start_62_, v_w_49_, v_expr_63_);
v_expr_53_ = v___x_64_;
goto v___jp_52_;
}
case 3:
{
lean_object* v_lhs_65_; uint8_t v_op_66_; lean_object* v_rhs_67_; lean_object* v___x_68_; 
v_lhs_65_ = lean_ctor_get(v___x_55_, 1);
lean_inc_ref(v_lhs_65_);
v_op_66_ = lean_ctor_get_uint8(v___x_55_, sizeof(void*)*3 + 8);
v_rhs_67_ = lean_ctor_get(v___x_55_, 2);
lean_inc_ref(v_rhs_67_);
lean_dec_ref_known(v___x_55_, 3);
lean_inc(v_w_49_);
v___x_68_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_49_, v_lhs_65_, v_op_66_, v_rhs_67_);
v_expr_53_ = v___x_68_;
goto v___jp_52_;
}
case 4:
{
lean_object* v_op_69_; lean_object* v_operand_70_; lean_object* v___x_71_; 
v_op_69_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_op_69_);
v_operand_70_ = lean_ctor_get(v___x_55_, 2);
lean_inc_ref(v_operand_70_);
lean_dec_ref_known(v___x_55_, 3);
lean_inc(v_w_49_);
v___x_71_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_49_, v_op_69_, v_operand_70_);
v_expr_53_ = v___x_71_;
goto v___jp_52_;
}
case 5:
{
lean_object* v_l_72_; lean_object* v_r_73_; lean_object* v_lhs_74_; lean_object* v_rhs_75_; lean_object* v___x_76_; 
v_l_72_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_l_72_);
v_r_73_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_r_73_);
v_lhs_74_ = lean_ctor_get(v___x_55_, 3);
lean_inc_ref(v_lhs_74_);
v_rhs_75_ = lean_ctor_get(v___x_55_, 4);
lean_inc_ref(v_rhs_75_);
lean_dec_ref_known(v___x_55_, 5);
lean_inc(v_w_49_);
v___x_76_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_72_, v_r_73_, v_w_49_, v_lhs_74_, v_rhs_75_);
v_expr_53_ = v___x_76_;
goto v___jp_52_;
}
case 6:
{
lean_object* v_w_77_; lean_object* v_n_78_; lean_object* v_expr_79_; lean_object* v___x_80_; 
v_w_77_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_w_77_);
v_n_78_ = lean_ctor_get(v___x_55_, 2);
lean_inc(v_n_78_);
v_expr_79_ = lean_ctor_get(v___x_55_, 3);
lean_inc_ref(v_expr_79_);
lean_dec_ref_known(v___x_55_, 4);
lean_inc(v_w_49_);
v___x_80_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_77_, v_w_49_, v_n_78_, v_expr_79_);
v_expr_53_ = v___x_80_;
goto v___jp_52_;
}
case 7:
{
lean_object* v_n_81_; lean_object* v_lhs_82_; lean_object* v_rhs_83_; lean_object* v___x_84_; 
v_n_81_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_n_81_);
v_lhs_82_ = lean_ctor_get(v___x_55_, 2);
lean_inc_ref(v_lhs_82_);
v_rhs_83_ = lean_ctor_get(v___x_55_, 3);
lean_inc_ref(v_rhs_83_);
lean_dec_ref_known(v___x_55_, 4);
lean_inc(v_w_49_);
v___x_84_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_49_, v_n_81_, v_lhs_82_, v_rhs_83_);
v_expr_53_ = v___x_84_;
goto v___jp_52_;
}
case 8:
{
lean_object* v_n_85_; lean_object* v_lhs_86_; lean_object* v_rhs_87_; lean_object* v___x_88_; 
v_n_85_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_n_85_);
v_lhs_86_ = lean_ctor_get(v___x_55_, 2);
lean_inc_ref(v_lhs_86_);
v_rhs_87_ = lean_ctor_get(v___x_55_, 3);
lean_inc_ref(v_rhs_87_);
lean_dec_ref_known(v___x_55_, 4);
lean_inc(v_w_49_);
v___x_88_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_49_, v_n_85_, v_lhs_86_, v_rhs_87_);
v_expr_53_ = v___x_88_;
goto v___jp_52_;
}
default: 
{
lean_object* v_n_89_; lean_object* v_lhs_90_; lean_object* v_rhs_91_; lean_object* v___x_92_; 
v_n_89_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_n_89_);
v_lhs_90_ = lean_ctor_get(v___x_55_, 2);
lean_inc_ref(v_lhs_90_);
v_rhs_91_ = lean_ctor_get(v___x_55_, 3);
lean_inc_ref(v_rhs_91_);
lean_dec_ref_known(v___x_55_, 4);
lean_inc(v_w_49_);
v___x_92_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_49_, v_n_89_, v_lhs_90_, v_rhs_91_);
v_expr_53_ = v___x_92_;
goto v___jp_52_;
}
}
v___jp_52_:
{
lean_object* v___x_54_; 
v___x_54_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_49_, v_start_50_, v_w_36_, v_expr_53_);
return v___x_54_;
}
}
case 3:
{
lean_object* v_lhs_93_; uint8_t v_op_94_; lean_object* v_rhs_95_; lean_object* v_lhs_97_; lean_object* v_rhs_98_; lean_object* v___x_100_; lean_object* v___x_101_; 
v_lhs_93_ = lean_ctor_get(v_expr_37_, 1);
lean_inc_ref(v_lhs_93_);
v_op_94_ = lean_ctor_get_uint8(v_expr_37_, sizeof(void*)*3 + 8);
v_rhs_95_ = lean_ctor_get(v_expr_37_, 2);
lean_inc_ref(v_rhs_95_);
lean_dec_ref_known(v_expr_37_, 3);
lean_inc_n(v_w_36_, 2);
lean_inc_ref(v_inst_35_);
v___x_100_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_lhs_93_, v_a_38_, v_a_39_);
v___x_101_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_rhs_95_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_100_))
{
case 0:
{
lean_object* v_idx_102_; lean_object* v___x_103_; 
v_idx_102_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_idx_102_);
lean_dec_ref_known(v___x_100_, 2);
lean_inc(v_w_36_);
v___x_103_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_102_);
v_lhs_97_ = v___x_103_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 1:
{
switch(lean_obj_tag(v___x_101_))
{
case 0:
{
lean_object* v_val_104_; lean_object* v_idx_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v_val_104_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_104_);
lean_dec_ref_known(v___x_100_, 2);
v_idx_105_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_idx_105_);
lean_dec_ref_known(v___x_101_, 2);
lean_inc_n(v_w_36_, 2);
v___x_106_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_104_);
v___x_107_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_105_);
v_lhs_97_ = v___x_106_;
v_rhs_98_ = v___x_107_;
goto v___jp_96_;
}
case 1:
{
lean_object* v_val_108_; lean_object* v_val_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_val_108_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_108_);
lean_dec_ref_known(v___x_100_, 2);
v_val_109_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_val_109_);
lean_dec_ref_known(v___x_101_, 2);
v___x_110_ = l_Std_Tactic_BVDecide_BVBinOp_eval(v_w_36_, v_op_94_, v_val_108_, v_val_109_);
lean_dec(v_val_109_);
lean_dec(v_val_108_);
v___x_111_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_110_);
return v___x_111_;
}
case 2:
{
lean_object* v_val_112_; lean_object* v_w_113_; lean_object* v_start_114_; lean_object* v_expr_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v_val_112_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_112_);
lean_dec_ref_known(v___x_100_, 2);
v_w_113_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_w_113_);
v_start_114_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_start_114_);
v_expr_115_ = lean_ctor_get(v___x_101_, 3);
lean_inc_ref(v_expr_115_);
lean_dec_ref_known(v___x_101_, 4);
lean_inc_n(v_w_36_, 2);
v___x_116_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_112_);
v___x_117_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_113_, v_start_114_, v_w_36_, v_expr_115_);
v_lhs_97_ = v___x_116_;
v_rhs_98_ = v___x_117_;
goto v___jp_96_;
}
case 3:
{
lean_object* v_val_118_; lean_object* v_lhs_119_; uint8_t v_op_120_; lean_object* v_rhs_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v_val_118_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_118_);
lean_dec_ref_known(v___x_100_, 2);
v_lhs_119_ = lean_ctor_get(v___x_101_, 1);
lean_inc_ref(v_lhs_119_);
v_op_120_ = lean_ctor_get_uint8(v___x_101_, sizeof(void*)*3 + 8);
v_rhs_121_ = lean_ctor_get(v___x_101_, 2);
lean_inc_ref(v_rhs_121_);
lean_dec_ref_known(v___x_101_, 3);
lean_inc_n(v_w_36_, 2);
v___x_122_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_118_);
v___x_123_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_119_, v_op_120_, v_rhs_121_);
v_lhs_97_ = v___x_122_;
v_rhs_98_ = v___x_123_;
goto v___jp_96_;
}
case 4:
{
lean_object* v_val_124_; lean_object* v_op_125_; lean_object* v_operand_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v_val_124_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_124_);
lean_dec_ref_known(v___x_100_, 2);
v_op_125_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_op_125_);
v_operand_126_ = lean_ctor_get(v___x_101_, 2);
lean_inc_ref(v_operand_126_);
lean_dec_ref_known(v___x_101_, 3);
lean_inc_n(v_w_36_, 2);
v___x_127_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_124_);
v___x_128_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_125_, v_operand_126_);
v_lhs_97_ = v___x_127_;
v_rhs_98_ = v___x_128_;
goto v___jp_96_;
}
case 5:
{
lean_object* v_val_129_; lean_object* v_l_130_; lean_object* v_r_131_; lean_object* v_lhs_132_; lean_object* v_rhs_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v_val_129_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_129_);
lean_dec_ref_known(v___x_100_, 2);
v_l_130_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_l_130_);
v_r_131_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_r_131_);
v_lhs_132_ = lean_ctor_get(v___x_101_, 3);
lean_inc_ref(v_lhs_132_);
v_rhs_133_ = lean_ctor_get(v___x_101_, 4);
lean_inc_ref(v_rhs_133_);
lean_dec_ref_known(v___x_101_, 5);
lean_inc_n(v_w_36_, 2);
v___x_134_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_129_);
v___x_135_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_130_, v_r_131_, v_w_36_, v_lhs_132_, v_rhs_133_);
v_lhs_97_ = v___x_134_;
v_rhs_98_ = v___x_135_;
goto v___jp_96_;
}
case 6:
{
lean_object* v_val_136_; lean_object* v_w_137_; lean_object* v_n_138_; lean_object* v_expr_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v_val_136_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_136_);
lean_dec_ref_known(v___x_100_, 2);
v_w_137_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_w_137_);
v_n_138_ = lean_ctor_get(v___x_101_, 2);
lean_inc(v_n_138_);
v_expr_139_ = lean_ctor_get(v___x_101_, 3);
lean_inc_ref(v_expr_139_);
lean_dec_ref_known(v___x_101_, 4);
lean_inc_n(v_w_36_, 2);
v___x_140_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_136_);
v___x_141_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_137_, v_w_36_, v_n_138_, v_expr_139_);
v_lhs_97_ = v___x_140_;
v_rhs_98_ = v___x_141_;
goto v___jp_96_;
}
case 7:
{
lean_object* v_val_142_; lean_object* v_n_143_; lean_object* v_lhs_144_; lean_object* v_rhs_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v_val_142_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_142_);
lean_dec_ref_known(v___x_100_, 2);
v_n_143_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_n_143_);
v_lhs_144_ = lean_ctor_get(v___x_101_, 2);
lean_inc_ref(v_lhs_144_);
v_rhs_145_ = lean_ctor_get(v___x_101_, 3);
lean_inc_ref(v_rhs_145_);
lean_dec_ref_known(v___x_101_, 4);
lean_inc_n(v_w_36_, 2);
v___x_146_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_142_);
v___x_147_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_143_, v_lhs_144_, v_rhs_145_);
v_lhs_97_ = v___x_146_;
v_rhs_98_ = v___x_147_;
goto v___jp_96_;
}
case 8:
{
lean_object* v_val_148_; lean_object* v_n_149_; lean_object* v_lhs_150_; lean_object* v_rhs_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v_val_148_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_148_);
lean_dec_ref_known(v___x_100_, 2);
v_n_149_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_n_149_);
v_lhs_150_ = lean_ctor_get(v___x_101_, 2);
lean_inc_ref(v_lhs_150_);
v_rhs_151_ = lean_ctor_get(v___x_101_, 3);
lean_inc_ref(v_rhs_151_);
lean_dec_ref_known(v___x_101_, 4);
lean_inc_n(v_w_36_, 2);
v___x_152_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_148_);
v___x_153_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_149_, v_lhs_150_, v_rhs_151_);
v_lhs_97_ = v___x_152_;
v_rhs_98_ = v___x_153_;
goto v___jp_96_;
}
default: 
{
lean_object* v_val_154_; lean_object* v_n_155_; lean_object* v_lhs_156_; lean_object* v_rhs_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v_val_154_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_val_154_);
lean_dec_ref_known(v___x_100_, 2);
v_n_155_ = lean_ctor_get(v___x_101_, 1);
lean_inc(v_n_155_);
v_lhs_156_ = lean_ctor_get(v___x_101_, 2);
lean_inc_ref(v_lhs_156_);
v_rhs_157_ = lean_ctor_get(v___x_101_, 3);
lean_inc_ref(v_rhs_157_);
lean_dec_ref_known(v___x_101_, 4);
lean_inc_n(v_w_36_, 2);
v___x_158_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_154_);
v___x_159_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_155_, v_lhs_156_, v_rhs_157_);
v_lhs_97_ = v___x_158_;
v_rhs_98_ = v___x_159_;
goto v___jp_96_;
}
}
}
case 2:
{
lean_object* v_w_160_; lean_object* v_start_161_; lean_object* v_expr_162_; lean_object* v___x_163_; 
v_w_160_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_w_160_);
v_start_161_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_start_161_);
v_expr_162_ = lean_ctor_get(v___x_100_, 3);
lean_inc_ref(v_expr_162_);
lean_dec_ref_known(v___x_100_, 4);
lean_inc(v_w_36_);
v___x_163_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_160_, v_start_161_, v_w_36_, v_expr_162_);
v_lhs_97_ = v___x_163_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 3:
{
lean_object* v_lhs_164_; uint8_t v_op_165_; lean_object* v_rhs_166_; lean_object* v___x_167_; 
v_lhs_164_ = lean_ctor_get(v___x_100_, 1);
lean_inc_ref(v_lhs_164_);
v_op_165_ = lean_ctor_get_uint8(v___x_100_, sizeof(void*)*3 + 8);
v_rhs_166_ = lean_ctor_get(v___x_100_, 2);
lean_inc_ref(v_rhs_166_);
lean_dec_ref_known(v___x_100_, 3);
lean_inc(v_w_36_);
v___x_167_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_164_, v_op_165_, v_rhs_166_);
v_lhs_97_ = v___x_167_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 4:
{
lean_object* v_op_168_; lean_object* v_operand_169_; lean_object* v___x_170_; 
v_op_168_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_op_168_);
v_operand_169_ = lean_ctor_get(v___x_100_, 2);
lean_inc_ref(v_operand_169_);
lean_dec_ref_known(v___x_100_, 3);
lean_inc(v_w_36_);
v___x_170_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_168_, v_operand_169_);
v_lhs_97_ = v___x_170_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 5:
{
lean_object* v_l_171_; lean_object* v_r_172_; lean_object* v_lhs_173_; lean_object* v_rhs_174_; lean_object* v___x_175_; 
v_l_171_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_l_171_);
v_r_172_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_r_172_);
v_lhs_173_ = lean_ctor_get(v___x_100_, 3);
lean_inc_ref(v_lhs_173_);
v_rhs_174_ = lean_ctor_get(v___x_100_, 4);
lean_inc_ref(v_rhs_174_);
lean_dec_ref_known(v___x_100_, 5);
lean_inc(v_w_36_);
v___x_175_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_171_, v_r_172_, v_w_36_, v_lhs_173_, v_rhs_174_);
v_lhs_97_ = v___x_175_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 6:
{
lean_object* v_w_176_; lean_object* v_n_177_; lean_object* v_expr_178_; lean_object* v___x_179_; 
v_w_176_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_w_176_);
v_n_177_ = lean_ctor_get(v___x_100_, 2);
lean_inc(v_n_177_);
v_expr_178_ = lean_ctor_get(v___x_100_, 3);
lean_inc_ref(v_expr_178_);
lean_dec_ref_known(v___x_100_, 4);
lean_inc(v_w_36_);
v___x_179_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_176_, v_w_36_, v_n_177_, v_expr_178_);
v_lhs_97_ = v___x_179_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 7:
{
lean_object* v_n_180_; lean_object* v_lhs_181_; lean_object* v_rhs_182_; lean_object* v___x_183_; 
v_n_180_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_n_180_);
v_lhs_181_ = lean_ctor_get(v___x_100_, 2);
lean_inc_ref(v_lhs_181_);
v_rhs_182_ = lean_ctor_get(v___x_100_, 3);
lean_inc_ref(v_rhs_182_);
lean_dec_ref_known(v___x_100_, 4);
lean_inc(v_w_36_);
v___x_183_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_180_, v_lhs_181_, v_rhs_182_);
v_lhs_97_ = v___x_183_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
case 8:
{
lean_object* v_n_184_; lean_object* v_lhs_185_; lean_object* v_rhs_186_; lean_object* v___x_187_; 
v_n_184_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_n_184_);
v_lhs_185_ = lean_ctor_get(v___x_100_, 2);
lean_inc_ref(v_lhs_185_);
v_rhs_186_ = lean_ctor_get(v___x_100_, 3);
lean_inc_ref(v_rhs_186_);
lean_dec_ref_known(v___x_100_, 4);
lean_inc(v_w_36_);
v___x_187_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_184_, v_lhs_185_, v_rhs_186_);
v_lhs_97_ = v___x_187_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
default: 
{
lean_object* v_n_188_; lean_object* v_lhs_189_; lean_object* v_rhs_190_; lean_object* v___x_191_; 
v_n_188_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_n_188_);
v_lhs_189_ = lean_ctor_get(v___x_100_, 2);
lean_inc_ref(v_lhs_189_);
v_rhs_190_ = lean_ctor_get(v___x_100_, 3);
lean_inc_ref(v_rhs_190_);
lean_dec_ref_known(v___x_100_, 4);
lean_inc(v_w_36_);
v___x_191_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_188_, v_lhs_189_, v_rhs_190_);
v_lhs_97_ = v___x_191_;
v_rhs_98_ = v___x_101_;
goto v___jp_96_;
}
}
v___jp_96_:
{
lean_object* v___x_99_; 
v___x_99_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_97_, v_op_94_, v_rhs_98_);
return v___x_99_;
}
}
case 4:
{
lean_object* v_op_192_; lean_object* v_operand_193_; lean_object* v_operand_195_; lean_object* v___x_197_; 
v_op_192_ = lean_ctor_get(v_expr_37_, 1);
lean_inc(v_op_192_);
v_operand_193_ = lean_ctor_get(v_expr_37_, 2);
lean_inc_ref(v_operand_193_);
lean_dec_ref_known(v_expr_37_, 3);
lean_inc(v_w_36_);
v___x_197_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_operand_193_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_197_))
{
case 0:
{
lean_object* v_idx_198_; lean_object* v___x_199_; 
v_idx_198_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_idx_198_);
lean_dec_ref_known(v___x_197_, 2);
lean_inc(v_w_36_);
v___x_199_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_198_);
v_operand_195_ = v___x_199_;
goto v___jp_194_;
}
case 1:
{
lean_object* v_val_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_val_200_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_val_200_);
lean_dec_ref_known(v___x_197_, 2);
lean_inc(v_w_36_);
v___x_201_ = l_Std_Tactic_BVDecide_BVUnOp_eval(v_w_36_, v_op_192_, v_val_200_);
lean_dec(v_op_192_);
v___x_202_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_201_);
return v___x_202_;
}
case 2:
{
lean_object* v_w_203_; lean_object* v_start_204_; lean_object* v_expr_205_; lean_object* v___x_206_; 
v_w_203_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_w_203_);
v_start_204_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_start_204_);
v_expr_205_ = lean_ctor_get(v___x_197_, 3);
lean_inc_ref(v_expr_205_);
lean_dec_ref_known(v___x_197_, 4);
lean_inc(v_w_36_);
v___x_206_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_203_, v_start_204_, v_w_36_, v_expr_205_);
v_operand_195_ = v___x_206_;
goto v___jp_194_;
}
case 3:
{
lean_object* v_lhs_207_; uint8_t v_op_208_; lean_object* v_rhs_209_; lean_object* v___x_210_; 
v_lhs_207_ = lean_ctor_get(v___x_197_, 1);
lean_inc_ref(v_lhs_207_);
v_op_208_ = lean_ctor_get_uint8(v___x_197_, sizeof(void*)*3 + 8);
v_rhs_209_ = lean_ctor_get(v___x_197_, 2);
lean_inc_ref(v_rhs_209_);
lean_dec_ref_known(v___x_197_, 3);
lean_inc(v_w_36_);
v___x_210_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_207_, v_op_208_, v_rhs_209_);
v_operand_195_ = v___x_210_;
goto v___jp_194_;
}
case 4:
{
lean_object* v_op_211_; lean_object* v_operand_212_; lean_object* v___x_213_; 
v_op_211_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_op_211_);
v_operand_212_ = lean_ctor_get(v___x_197_, 2);
lean_inc_ref(v_operand_212_);
lean_dec_ref_known(v___x_197_, 3);
lean_inc(v_w_36_);
v___x_213_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_211_, v_operand_212_);
v_operand_195_ = v___x_213_;
goto v___jp_194_;
}
case 5:
{
lean_object* v_l_214_; lean_object* v_r_215_; lean_object* v_lhs_216_; lean_object* v_rhs_217_; lean_object* v___x_218_; 
v_l_214_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_l_214_);
v_r_215_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_r_215_);
v_lhs_216_ = lean_ctor_get(v___x_197_, 3);
lean_inc_ref(v_lhs_216_);
v_rhs_217_ = lean_ctor_get(v___x_197_, 4);
lean_inc_ref(v_rhs_217_);
lean_dec_ref_known(v___x_197_, 5);
lean_inc(v_w_36_);
v___x_218_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_214_, v_r_215_, v_w_36_, v_lhs_216_, v_rhs_217_);
v_operand_195_ = v___x_218_;
goto v___jp_194_;
}
case 6:
{
lean_object* v_w_219_; lean_object* v_n_220_; lean_object* v_expr_221_; lean_object* v___x_222_; 
v_w_219_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_w_219_);
v_n_220_ = lean_ctor_get(v___x_197_, 2);
lean_inc(v_n_220_);
v_expr_221_ = lean_ctor_get(v___x_197_, 3);
lean_inc_ref(v_expr_221_);
lean_dec_ref_known(v___x_197_, 4);
lean_inc(v_w_36_);
v___x_222_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_219_, v_w_36_, v_n_220_, v_expr_221_);
v_operand_195_ = v___x_222_;
goto v___jp_194_;
}
case 7:
{
lean_object* v_n_223_; lean_object* v_lhs_224_; lean_object* v_rhs_225_; lean_object* v___x_226_; 
v_n_223_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_n_223_);
v_lhs_224_ = lean_ctor_get(v___x_197_, 2);
lean_inc_ref(v_lhs_224_);
v_rhs_225_ = lean_ctor_get(v___x_197_, 3);
lean_inc_ref(v_rhs_225_);
lean_dec_ref_known(v___x_197_, 4);
lean_inc(v_w_36_);
v___x_226_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_223_, v_lhs_224_, v_rhs_225_);
v_operand_195_ = v___x_226_;
goto v___jp_194_;
}
case 8:
{
lean_object* v_n_227_; lean_object* v_lhs_228_; lean_object* v_rhs_229_; lean_object* v___x_230_; 
v_n_227_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_n_227_);
v_lhs_228_ = lean_ctor_get(v___x_197_, 2);
lean_inc_ref(v_lhs_228_);
v_rhs_229_ = lean_ctor_get(v___x_197_, 3);
lean_inc_ref(v_rhs_229_);
lean_dec_ref_known(v___x_197_, 4);
lean_inc(v_w_36_);
v___x_230_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_227_, v_lhs_228_, v_rhs_229_);
v_operand_195_ = v___x_230_;
goto v___jp_194_;
}
default: 
{
lean_object* v_n_231_; lean_object* v_lhs_232_; lean_object* v_rhs_233_; lean_object* v___x_234_; 
v_n_231_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_n_231_);
v_lhs_232_ = lean_ctor_get(v___x_197_, 2);
lean_inc_ref(v_lhs_232_);
v_rhs_233_ = lean_ctor_get(v___x_197_, 3);
lean_inc_ref(v_rhs_233_);
lean_dec_ref_known(v___x_197_, 4);
lean_inc(v_w_36_);
v___x_234_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_231_, v_lhs_232_, v_rhs_233_);
v_operand_195_ = v___x_234_;
goto v___jp_194_;
}
}
v___jp_194_:
{
lean_object* v___x_196_; 
v___x_196_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_192_, v_operand_195_);
return v___x_196_;
}
}
case 5:
{
lean_object* v_l_235_; lean_object* v_r_236_; lean_object* v_lhs_237_; lean_object* v_rhs_238_; lean_object* v_lhs_240_; lean_object* v_rhs_241_; lean_object* v___x_243_; lean_object* v___x_244_; 
v_l_235_ = lean_ctor_get(v_expr_37_, 0);
lean_inc_n(v_l_235_, 2);
v_r_236_ = lean_ctor_get(v_expr_37_, 1);
lean_inc_n(v_r_236_, 2);
v_lhs_237_ = lean_ctor_get(v_expr_37_, 3);
lean_inc_ref(v_lhs_237_);
v_rhs_238_ = lean_ctor_get(v_expr_37_, 4);
lean_inc_ref(v_rhs_238_);
lean_dec_ref_known(v_expr_37_, 5);
lean_inc_ref(v_inst_35_);
v___x_243_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_l_235_, v_lhs_237_, v_a_38_, v_a_39_);
v___x_244_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_r_236_, v_rhs_238_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_243_))
{
case 0:
{
lean_object* v_idx_245_; lean_object* v___x_246_; 
v_idx_245_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_idx_245_);
lean_dec_ref_known(v___x_243_, 2);
lean_inc(v_l_235_);
v___x_246_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_l_235_, v_idx_245_);
v_lhs_240_ = v___x_246_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 1:
{
switch(lean_obj_tag(v___x_244_))
{
case 0:
{
lean_object* v_val_247_; lean_object* v_idx_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v_val_247_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_247_);
lean_dec_ref_known(v___x_243_, 2);
v_idx_248_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_idx_248_);
lean_dec_ref_known(v___x_244_, 2);
lean_inc(v_l_235_);
v___x_249_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_247_);
lean_inc(v_r_236_);
v___x_250_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_r_236_, v_idx_248_);
v_lhs_240_ = v___x_249_;
v_rhs_241_ = v___x_250_;
goto v___jp_239_;
}
case 1:
{
lean_object* v_val_251_; lean_object* v_val_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
lean_dec(v_l_235_);
v_val_251_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_251_);
lean_dec_ref_known(v___x_243_, 2);
v_val_252_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_val_252_);
lean_dec_ref_known(v___x_244_, 2);
v___x_253_ = l_BitVec_append___redArg(v_r_236_, v_val_251_, v_val_252_);
lean_dec(v_val_252_);
lean_dec(v_val_251_);
lean_dec(v_r_236_);
v___x_254_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_253_);
return v___x_254_;
}
case 2:
{
lean_object* v_val_255_; lean_object* v_w_256_; lean_object* v_start_257_; lean_object* v_expr_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v_val_255_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_255_);
lean_dec_ref_known(v___x_243_, 2);
v_w_256_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_w_256_);
v_start_257_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_start_257_);
v_expr_258_ = lean_ctor_get(v___x_244_, 3);
lean_inc_ref(v_expr_258_);
lean_dec_ref_known(v___x_244_, 4);
lean_inc(v_l_235_);
v___x_259_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_255_);
lean_inc(v_r_236_);
v___x_260_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_256_, v_start_257_, v_r_236_, v_expr_258_);
v_lhs_240_ = v___x_259_;
v_rhs_241_ = v___x_260_;
goto v___jp_239_;
}
case 3:
{
lean_object* v_val_261_; lean_object* v_lhs_262_; uint8_t v_op_263_; lean_object* v_rhs_264_; lean_object* v___x_265_; lean_object* v___x_266_; 
v_val_261_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_261_);
lean_dec_ref_known(v___x_243_, 2);
v_lhs_262_ = lean_ctor_get(v___x_244_, 1);
lean_inc_ref(v_lhs_262_);
v_op_263_ = lean_ctor_get_uint8(v___x_244_, sizeof(void*)*3 + 8);
v_rhs_264_ = lean_ctor_get(v___x_244_, 2);
lean_inc_ref(v_rhs_264_);
lean_dec_ref_known(v___x_244_, 3);
lean_inc(v_l_235_);
v___x_265_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_261_);
lean_inc(v_r_236_);
v___x_266_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_r_236_, v_lhs_262_, v_op_263_, v_rhs_264_);
v_lhs_240_ = v___x_265_;
v_rhs_241_ = v___x_266_;
goto v___jp_239_;
}
case 4:
{
lean_object* v_val_267_; lean_object* v_op_268_; lean_object* v_operand_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v_val_267_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_267_);
lean_dec_ref_known(v___x_243_, 2);
v_op_268_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_op_268_);
v_operand_269_ = lean_ctor_get(v___x_244_, 2);
lean_inc_ref(v_operand_269_);
lean_dec_ref_known(v___x_244_, 3);
lean_inc(v_l_235_);
v___x_270_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_267_);
lean_inc(v_r_236_);
v___x_271_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_r_236_, v_op_268_, v_operand_269_);
v_lhs_240_ = v___x_270_;
v_rhs_241_ = v___x_271_;
goto v___jp_239_;
}
case 5:
{
lean_object* v_val_272_; lean_object* v_l_273_; lean_object* v_r_274_; lean_object* v_lhs_275_; lean_object* v_rhs_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v_val_272_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_272_);
lean_dec_ref_known(v___x_243_, 2);
v_l_273_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_l_273_);
v_r_274_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_r_274_);
v_lhs_275_ = lean_ctor_get(v___x_244_, 3);
lean_inc_ref(v_lhs_275_);
v_rhs_276_ = lean_ctor_get(v___x_244_, 4);
lean_inc_ref(v_rhs_276_);
lean_dec_ref_known(v___x_244_, 5);
lean_inc(v_l_235_);
v___x_277_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_272_);
lean_inc(v_r_236_);
v___x_278_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_273_, v_r_274_, v_r_236_, v_lhs_275_, v_rhs_276_);
v_lhs_240_ = v___x_277_;
v_rhs_241_ = v___x_278_;
goto v___jp_239_;
}
case 6:
{
lean_object* v_val_279_; lean_object* v_w_280_; lean_object* v_n_281_; lean_object* v_expr_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v_val_279_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_279_);
lean_dec_ref_known(v___x_243_, 2);
v_w_280_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_w_280_);
v_n_281_ = lean_ctor_get(v___x_244_, 2);
lean_inc(v_n_281_);
v_expr_282_ = lean_ctor_get(v___x_244_, 3);
lean_inc_ref(v_expr_282_);
lean_dec_ref_known(v___x_244_, 4);
lean_inc(v_l_235_);
v___x_283_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_279_);
lean_inc(v_r_236_);
v___x_284_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_280_, v_r_236_, v_n_281_, v_expr_282_);
v_lhs_240_ = v___x_283_;
v_rhs_241_ = v___x_284_;
goto v___jp_239_;
}
case 7:
{
lean_object* v_val_285_; lean_object* v_n_286_; lean_object* v_lhs_287_; lean_object* v_rhs_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v_val_285_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_285_);
lean_dec_ref_known(v___x_243_, 2);
v_n_286_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_n_286_);
v_lhs_287_ = lean_ctor_get(v___x_244_, 2);
lean_inc_ref(v_lhs_287_);
v_rhs_288_ = lean_ctor_get(v___x_244_, 3);
lean_inc_ref(v_rhs_288_);
lean_dec_ref_known(v___x_244_, 4);
lean_inc(v_l_235_);
v___x_289_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_285_);
lean_inc(v_r_236_);
v___x_290_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_r_236_, v_n_286_, v_lhs_287_, v_rhs_288_);
v_lhs_240_ = v___x_289_;
v_rhs_241_ = v___x_290_;
goto v___jp_239_;
}
case 8:
{
lean_object* v_val_291_; lean_object* v_n_292_; lean_object* v_lhs_293_; lean_object* v_rhs_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v_val_291_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_291_);
lean_dec_ref_known(v___x_243_, 2);
v_n_292_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_n_292_);
v_lhs_293_ = lean_ctor_get(v___x_244_, 2);
lean_inc_ref(v_lhs_293_);
v_rhs_294_ = lean_ctor_get(v___x_244_, 3);
lean_inc_ref(v_rhs_294_);
lean_dec_ref_known(v___x_244_, 4);
lean_inc(v_l_235_);
v___x_295_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_291_);
lean_inc(v_r_236_);
v___x_296_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_r_236_, v_n_292_, v_lhs_293_, v_rhs_294_);
v_lhs_240_ = v___x_295_;
v_rhs_241_ = v___x_296_;
goto v___jp_239_;
}
default: 
{
lean_object* v_val_297_; lean_object* v_n_298_; lean_object* v_lhs_299_; lean_object* v_rhs_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v_val_297_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_val_297_);
lean_dec_ref_known(v___x_243_, 2);
v_n_298_ = lean_ctor_get(v___x_244_, 1);
lean_inc(v_n_298_);
v_lhs_299_ = lean_ctor_get(v___x_244_, 2);
lean_inc_ref(v_lhs_299_);
v_rhs_300_ = lean_ctor_get(v___x_244_, 3);
lean_inc_ref(v_rhs_300_);
lean_dec_ref_known(v___x_244_, 4);
lean_inc(v_l_235_);
v___x_301_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_l_235_, v_val_297_);
lean_inc(v_r_236_);
v___x_302_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_r_236_, v_n_298_, v_lhs_299_, v_rhs_300_);
v_lhs_240_ = v___x_301_;
v_rhs_241_ = v___x_302_;
goto v___jp_239_;
}
}
}
case 2:
{
lean_object* v_w_303_; lean_object* v_start_304_; lean_object* v_expr_305_; lean_object* v___x_306_; 
v_w_303_ = lean_ctor_get(v___x_243_, 0);
lean_inc(v_w_303_);
v_start_304_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_start_304_);
v_expr_305_ = lean_ctor_get(v___x_243_, 3);
lean_inc_ref(v_expr_305_);
lean_dec_ref_known(v___x_243_, 4);
lean_inc(v_l_235_);
v___x_306_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_303_, v_start_304_, v_l_235_, v_expr_305_);
v_lhs_240_ = v___x_306_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 3:
{
lean_object* v_lhs_307_; uint8_t v_op_308_; lean_object* v_rhs_309_; lean_object* v___x_310_; 
v_lhs_307_ = lean_ctor_get(v___x_243_, 1);
lean_inc_ref(v_lhs_307_);
v_op_308_ = lean_ctor_get_uint8(v___x_243_, sizeof(void*)*3 + 8);
v_rhs_309_ = lean_ctor_get(v___x_243_, 2);
lean_inc_ref(v_rhs_309_);
lean_dec_ref_known(v___x_243_, 3);
lean_inc(v_l_235_);
v___x_310_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_l_235_, v_lhs_307_, v_op_308_, v_rhs_309_);
v_lhs_240_ = v___x_310_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 4:
{
lean_object* v_op_311_; lean_object* v_operand_312_; lean_object* v___x_313_; 
v_op_311_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_op_311_);
v_operand_312_ = lean_ctor_get(v___x_243_, 2);
lean_inc_ref(v_operand_312_);
lean_dec_ref_known(v___x_243_, 3);
lean_inc(v_l_235_);
v___x_313_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_l_235_, v_op_311_, v_operand_312_);
v_lhs_240_ = v___x_313_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 5:
{
lean_object* v_l_314_; lean_object* v_r_315_; lean_object* v_lhs_316_; lean_object* v_rhs_317_; lean_object* v___x_318_; 
v_l_314_ = lean_ctor_get(v___x_243_, 0);
lean_inc(v_l_314_);
v_r_315_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_r_315_);
v_lhs_316_ = lean_ctor_get(v___x_243_, 3);
lean_inc_ref(v_lhs_316_);
v_rhs_317_ = lean_ctor_get(v___x_243_, 4);
lean_inc_ref(v_rhs_317_);
lean_dec_ref_known(v___x_243_, 5);
lean_inc(v_l_235_);
v___x_318_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_314_, v_r_315_, v_l_235_, v_lhs_316_, v_rhs_317_);
v_lhs_240_ = v___x_318_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 6:
{
lean_object* v_w_319_; lean_object* v_n_320_; lean_object* v_expr_321_; lean_object* v___x_322_; 
v_w_319_ = lean_ctor_get(v___x_243_, 0);
lean_inc(v_w_319_);
v_n_320_ = lean_ctor_get(v___x_243_, 2);
lean_inc(v_n_320_);
v_expr_321_ = lean_ctor_get(v___x_243_, 3);
lean_inc_ref(v_expr_321_);
lean_dec_ref_known(v___x_243_, 4);
lean_inc(v_l_235_);
v___x_322_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_319_, v_l_235_, v_n_320_, v_expr_321_);
v_lhs_240_ = v___x_322_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 7:
{
lean_object* v_n_323_; lean_object* v_lhs_324_; lean_object* v_rhs_325_; lean_object* v___x_326_; 
v_n_323_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_n_323_);
v_lhs_324_ = lean_ctor_get(v___x_243_, 2);
lean_inc_ref(v_lhs_324_);
v_rhs_325_ = lean_ctor_get(v___x_243_, 3);
lean_inc_ref(v_rhs_325_);
lean_dec_ref_known(v___x_243_, 4);
lean_inc(v_l_235_);
v___x_326_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_l_235_, v_n_323_, v_lhs_324_, v_rhs_325_);
v_lhs_240_ = v___x_326_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
case 8:
{
lean_object* v_n_327_; lean_object* v_lhs_328_; lean_object* v_rhs_329_; lean_object* v___x_330_; 
v_n_327_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_n_327_);
v_lhs_328_ = lean_ctor_get(v___x_243_, 2);
lean_inc_ref(v_lhs_328_);
v_rhs_329_ = lean_ctor_get(v___x_243_, 3);
lean_inc_ref(v_rhs_329_);
lean_dec_ref_known(v___x_243_, 4);
lean_inc(v_l_235_);
v___x_330_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_l_235_, v_n_327_, v_lhs_328_, v_rhs_329_);
v_lhs_240_ = v___x_330_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
default: 
{
lean_object* v_n_331_; lean_object* v_lhs_332_; lean_object* v_rhs_333_; lean_object* v___x_334_; 
v_n_331_ = lean_ctor_get(v___x_243_, 1);
lean_inc(v_n_331_);
v_lhs_332_ = lean_ctor_get(v___x_243_, 2);
lean_inc_ref(v_lhs_332_);
v_rhs_333_ = lean_ctor_get(v___x_243_, 3);
lean_inc_ref(v_rhs_333_);
lean_dec_ref_known(v___x_243_, 4);
lean_inc(v_l_235_);
v___x_334_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_l_235_, v_n_331_, v_lhs_332_, v_rhs_333_);
v_lhs_240_ = v___x_334_;
v_rhs_241_ = v___x_244_;
goto v___jp_239_;
}
}
v___jp_239_:
{
lean_object* v___x_242_; 
v___x_242_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_235_, v_r_236_, v_w_36_, v_lhs_240_, v_rhs_241_);
return v___x_242_;
}
}
case 6:
{
lean_object* v_w_335_; lean_object* v_n_336_; lean_object* v_expr_337_; lean_object* v_expr_339_; lean_object* v___x_341_; 
v_w_335_ = lean_ctor_get(v_expr_37_, 0);
lean_inc_n(v_w_335_, 2);
v_n_336_ = lean_ctor_get(v_expr_37_, 2);
lean_inc(v_n_336_);
v_expr_337_ = lean_ctor_get(v_expr_37_, 3);
lean_inc_ref(v_expr_337_);
lean_dec_ref_known(v_expr_37_, 4);
v___x_341_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_335_, v_expr_337_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_341_))
{
case 0:
{
lean_object* v_idx_342_; lean_object* v___x_343_; 
v_idx_342_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_idx_342_);
lean_dec_ref_known(v___x_341_, 2);
lean_inc(v_w_335_);
v___x_343_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_335_, v_idx_342_);
v_expr_339_ = v___x_343_;
goto v___jp_338_;
}
case 1:
{
lean_object* v_val_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v_val_344_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_val_344_);
lean_dec_ref_known(v___x_341_, 2);
v___x_345_ = l_BitVec_replicate(v_w_335_, v_n_336_, v_val_344_);
lean_dec(v_val_344_);
lean_dec(v_n_336_);
lean_dec(v_w_335_);
v___x_346_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_345_);
return v___x_346_;
}
case 2:
{
lean_object* v_w_347_; lean_object* v_start_348_; lean_object* v_expr_349_; lean_object* v___x_350_; 
v_w_347_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_w_347_);
v_start_348_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_start_348_);
v_expr_349_ = lean_ctor_get(v___x_341_, 3);
lean_inc_ref(v_expr_349_);
lean_dec_ref_known(v___x_341_, 4);
lean_inc(v_w_335_);
v___x_350_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_347_, v_start_348_, v_w_335_, v_expr_349_);
v_expr_339_ = v___x_350_;
goto v___jp_338_;
}
case 3:
{
lean_object* v_lhs_351_; uint8_t v_op_352_; lean_object* v_rhs_353_; lean_object* v___x_354_; 
v_lhs_351_ = lean_ctor_get(v___x_341_, 1);
lean_inc_ref(v_lhs_351_);
v_op_352_ = lean_ctor_get_uint8(v___x_341_, sizeof(void*)*3 + 8);
v_rhs_353_ = lean_ctor_get(v___x_341_, 2);
lean_inc_ref(v_rhs_353_);
lean_dec_ref_known(v___x_341_, 3);
lean_inc(v_w_335_);
v___x_354_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_335_, v_lhs_351_, v_op_352_, v_rhs_353_);
v_expr_339_ = v___x_354_;
goto v___jp_338_;
}
case 4:
{
lean_object* v_op_355_; lean_object* v_operand_356_; lean_object* v___x_357_; 
v_op_355_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_op_355_);
v_operand_356_ = lean_ctor_get(v___x_341_, 2);
lean_inc_ref(v_operand_356_);
lean_dec_ref_known(v___x_341_, 3);
lean_inc(v_w_335_);
v___x_357_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_335_, v_op_355_, v_operand_356_);
v_expr_339_ = v___x_357_;
goto v___jp_338_;
}
case 5:
{
lean_object* v_l_358_; lean_object* v_r_359_; lean_object* v_lhs_360_; lean_object* v_rhs_361_; lean_object* v___x_362_; 
v_l_358_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_l_358_);
v_r_359_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_r_359_);
v_lhs_360_ = lean_ctor_get(v___x_341_, 3);
lean_inc_ref(v_lhs_360_);
v_rhs_361_ = lean_ctor_get(v___x_341_, 4);
lean_inc_ref(v_rhs_361_);
lean_dec_ref_known(v___x_341_, 5);
lean_inc(v_w_335_);
v___x_362_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_358_, v_r_359_, v_w_335_, v_lhs_360_, v_rhs_361_);
v_expr_339_ = v___x_362_;
goto v___jp_338_;
}
case 6:
{
lean_object* v_w_363_; lean_object* v_n_364_; lean_object* v_expr_365_; lean_object* v___x_366_; 
v_w_363_ = lean_ctor_get(v___x_341_, 0);
lean_inc(v_w_363_);
v_n_364_ = lean_ctor_get(v___x_341_, 2);
lean_inc(v_n_364_);
v_expr_365_ = lean_ctor_get(v___x_341_, 3);
lean_inc_ref(v_expr_365_);
lean_dec_ref_known(v___x_341_, 4);
lean_inc(v_w_335_);
v___x_366_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_363_, v_w_335_, v_n_364_, v_expr_365_);
v_expr_339_ = v___x_366_;
goto v___jp_338_;
}
case 7:
{
lean_object* v_n_367_; lean_object* v_lhs_368_; lean_object* v_rhs_369_; lean_object* v___x_370_; 
v_n_367_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_n_367_);
v_lhs_368_ = lean_ctor_get(v___x_341_, 2);
lean_inc_ref(v_lhs_368_);
v_rhs_369_ = lean_ctor_get(v___x_341_, 3);
lean_inc_ref(v_rhs_369_);
lean_dec_ref_known(v___x_341_, 4);
lean_inc(v_w_335_);
v___x_370_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_335_, v_n_367_, v_lhs_368_, v_rhs_369_);
v_expr_339_ = v___x_370_;
goto v___jp_338_;
}
case 8:
{
lean_object* v_n_371_; lean_object* v_lhs_372_; lean_object* v_rhs_373_; lean_object* v___x_374_; 
v_n_371_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_n_371_);
v_lhs_372_ = lean_ctor_get(v___x_341_, 2);
lean_inc_ref(v_lhs_372_);
v_rhs_373_ = lean_ctor_get(v___x_341_, 3);
lean_inc_ref(v_rhs_373_);
lean_dec_ref_known(v___x_341_, 4);
lean_inc(v_w_335_);
v___x_374_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_335_, v_n_371_, v_lhs_372_, v_rhs_373_);
v_expr_339_ = v___x_374_;
goto v___jp_338_;
}
default: 
{
lean_object* v_n_375_; lean_object* v_lhs_376_; lean_object* v_rhs_377_; lean_object* v___x_378_; 
v_n_375_ = lean_ctor_get(v___x_341_, 1);
lean_inc(v_n_375_);
v_lhs_376_ = lean_ctor_get(v___x_341_, 2);
lean_inc_ref(v_lhs_376_);
v_rhs_377_ = lean_ctor_get(v___x_341_, 3);
lean_inc_ref(v_rhs_377_);
lean_dec_ref_known(v___x_341_, 4);
lean_inc(v_w_335_);
v___x_378_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_335_, v_n_375_, v_lhs_376_, v_rhs_377_);
v_expr_339_ = v___x_378_;
goto v___jp_338_;
}
}
v___jp_338_:
{
lean_object* v___x_340_; 
v___x_340_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_335_, v_w_36_, v_n_336_, v_expr_339_);
return v___x_340_;
}
}
case 7:
{
lean_object* v_n_379_; lean_object* v_lhs_380_; lean_object* v_rhs_381_; lean_object* v_lhs_383_; lean_object* v_rhs_384_; lean_object* v___x_386_; lean_object* v___x_387_; 
v_n_379_ = lean_ctor_get(v_expr_37_, 1);
lean_inc_n(v_n_379_, 2);
v_lhs_380_ = lean_ctor_get(v_expr_37_, 2);
lean_inc_ref(v_lhs_380_);
v_rhs_381_ = lean_ctor_get(v_expr_37_, 3);
lean_inc_ref(v_rhs_381_);
lean_dec_ref_known(v_expr_37_, 4);
lean_inc(v_w_36_);
lean_inc_ref(v_inst_35_);
v___x_386_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_lhs_380_, v_a_38_, v_a_39_);
v___x_387_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_n_379_, v_rhs_381_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_386_))
{
case 0:
{
lean_object* v_idx_388_; lean_object* v___x_389_; 
v_idx_388_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_idx_388_);
lean_dec_ref_known(v___x_386_, 2);
lean_inc(v_w_36_);
v___x_389_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_388_);
v_lhs_383_ = v___x_389_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 1:
{
switch(lean_obj_tag(v___x_387_))
{
case 0:
{
lean_object* v_val_390_; lean_object* v_idx_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_val_390_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_390_);
lean_dec_ref_known(v___x_386_, 2);
v_idx_391_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_idx_391_);
lean_dec_ref_known(v___x_387_, 2);
lean_inc(v_w_36_);
v___x_392_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_390_);
lean_inc(v_n_379_);
v___x_393_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_n_379_, v_idx_391_);
v_lhs_383_ = v___x_392_;
v_rhs_384_ = v___x_393_;
goto v___jp_382_;
}
case 1:
{
lean_object* v_val_394_; lean_object* v_val_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
lean_dec(v_n_379_);
v_val_394_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_394_);
lean_dec_ref_known(v___x_386_, 2);
v_val_395_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_val_395_);
lean_dec_ref_known(v___x_387_, 2);
v___x_396_ = l_BitVec_shiftLeft(v_w_36_, v_val_394_, v_val_395_);
lean_dec(v_val_395_);
lean_dec(v_val_394_);
v___x_397_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_396_);
return v___x_397_;
}
case 2:
{
lean_object* v_val_398_; lean_object* v_w_399_; lean_object* v_start_400_; lean_object* v_expr_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v_val_398_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_398_);
lean_dec_ref_known(v___x_386_, 2);
v_w_399_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_w_399_);
v_start_400_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_start_400_);
v_expr_401_ = lean_ctor_get(v___x_387_, 3);
lean_inc_ref(v_expr_401_);
lean_dec_ref_known(v___x_387_, 4);
lean_inc(v_w_36_);
v___x_402_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_398_);
lean_inc(v_n_379_);
v___x_403_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_399_, v_start_400_, v_n_379_, v_expr_401_);
v_lhs_383_ = v___x_402_;
v_rhs_384_ = v___x_403_;
goto v___jp_382_;
}
case 3:
{
lean_object* v_val_404_; lean_object* v_lhs_405_; uint8_t v_op_406_; lean_object* v_rhs_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v_val_404_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_404_);
lean_dec_ref_known(v___x_386_, 2);
v_lhs_405_ = lean_ctor_get(v___x_387_, 1);
lean_inc_ref(v_lhs_405_);
v_op_406_ = lean_ctor_get_uint8(v___x_387_, sizeof(void*)*3 + 8);
v_rhs_407_ = lean_ctor_get(v___x_387_, 2);
lean_inc_ref(v_rhs_407_);
lean_dec_ref_known(v___x_387_, 3);
lean_inc(v_w_36_);
v___x_408_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_404_);
lean_inc(v_n_379_);
v___x_409_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_n_379_, v_lhs_405_, v_op_406_, v_rhs_407_);
v_lhs_383_ = v___x_408_;
v_rhs_384_ = v___x_409_;
goto v___jp_382_;
}
case 4:
{
lean_object* v_val_410_; lean_object* v_op_411_; lean_object* v_operand_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v_val_410_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_410_);
lean_dec_ref_known(v___x_386_, 2);
v_op_411_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_op_411_);
v_operand_412_ = lean_ctor_get(v___x_387_, 2);
lean_inc_ref(v_operand_412_);
lean_dec_ref_known(v___x_387_, 3);
lean_inc(v_w_36_);
v___x_413_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_410_);
lean_inc(v_n_379_);
v___x_414_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_n_379_, v_op_411_, v_operand_412_);
v_lhs_383_ = v___x_413_;
v_rhs_384_ = v___x_414_;
goto v___jp_382_;
}
case 5:
{
lean_object* v_val_415_; lean_object* v_l_416_; lean_object* v_r_417_; lean_object* v_lhs_418_; lean_object* v_rhs_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v_val_415_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_415_);
lean_dec_ref_known(v___x_386_, 2);
v_l_416_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_l_416_);
v_r_417_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_r_417_);
v_lhs_418_ = lean_ctor_get(v___x_387_, 3);
lean_inc_ref(v_lhs_418_);
v_rhs_419_ = lean_ctor_get(v___x_387_, 4);
lean_inc_ref(v_rhs_419_);
lean_dec_ref_known(v___x_387_, 5);
lean_inc(v_w_36_);
v___x_420_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_415_);
lean_inc(v_n_379_);
v___x_421_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_416_, v_r_417_, v_n_379_, v_lhs_418_, v_rhs_419_);
v_lhs_383_ = v___x_420_;
v_rhs_384_ = v___x_421_;
goto v___jp_382_;
}
case 6:
{
lean_object* v_val_422_; lean_object* v_w_423_; lean_object* v_n_424_; lean_object* v_expr_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v_val_422_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_422_);
lean_dec_ref_known(v___x_386_, 2);
v_w_423_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_w_423_);
v_n_424_ = lean_ctor_get(v___x_387_, 2);
lean_inc(v_n_424_);
v_expr_425_ = lean_ctor_get(v___x_387_, 3);
lean_inc_ref(v_expr_425_);
lean_dec_ref_known(v___x_387_, 4);
lean_inc(v_w_36_);
v___x_426_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_422_);
lean_inc(v_n_379_);
v___x_427_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_423_, v_n_379_, v_n_424_, v_expr_425_);
v_lhs_383_ = v___x_426_;
v_rhs_384_ = v___x_427_;
goto v___jp_382_;
}
case 7:
{
lean_object* v_val_428_; lean_object* v_n_429_; lean_object* v_lhs_430_; lean_object* v_rhs_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v_val_428_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_428_);
lean_dec_ref_known(v___x_386_, 2);
v_n_429_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_n_429_);
v_lhs_430_ = lean_ctor_get(v___x_387_, 2);
lean_inc_ref(v_lhs_430_);
v_rhs_431_ = lean_ctor_get(v___x_387_, 3);
lean_inc_ref(v_rhs_431_);
lean_dec_ref_known(v___x_387_, 4);
lean_inc(v_w_36_);
v___x_432_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_428_);
lean_inc(v_n_379_);
v___x_433_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_n_379_, v_n_429_, v_lhs_430_, v_rhs_431_);
v_lhs_383_ = v___x_432_;
v_rhs_384_ = v___x_433_;
goto v___jp_382_;
}
case 8:
{
lean_object* v_val_434_; lean_object* v_n_435_; lean_object* v_lhs_436_; lean_object* v_rhs_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v_val_434_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_434_);
lean_dec_ref_known(v___x_386_, 2);
v_n_435_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_n_435_);
v_lhs_436_ = lean_ctor_get(v___x_387_, 2);
lean_inc_ref(v_lhs_436_);
v_rhs_437_ = lean_ctor_get(v___x_387_, 3);
lean_inc_ref(v_rhs_437_);
lean_dec_ref_known(v___x_387_, 4);
lean_inc(v_w_36_);
v___x_438_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_434_);
lean_inc(v_n_379_);
v___x_439_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_n_379_, v_n_435_, v_lhs_436_, v_rhs_437_);
v_lhs_383_ = v___x_438_;
v_rhs_384_ = v___x_439_;
goto v___jp_382_;
}
default: 
{
lean_object* v_val_440_; lean_object* v_n_441_; lean_object* v_lhs_442_; lean_object* v_rhs_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v_val_440_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_val_440_);
lean_dec_ref_known(v___x_386_, 2);
v_n_441_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_n_441_);
v_lhs_442_ = lean_ctor_get(v___x_387_, 2);
lean_inc_ref(v_lhs_442_);
v_rhs_443_ = lean_ctor_get(v___x_387_, 3);
lean_inc_ref(v_rhs_443_);
lean_dec_ref_known(v___x_387_, 4);
lean_inc(v_w_36_);
v___x_444_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_440_);
lean_inc(v_n_379_);
v___x_445_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_n_379_, v_n_441_, v_lhs_442_, v_rhs_443_);
v_lhs_383_ = v___x_444_;
v_rhs_384_ = v___x_445_;
goto v___jp_382_;
}
}
}
case 2:
{
lean_object* v_w_446_; lean_object* v_start_447_; lean_object* v_expr_448_; lean_object* v___x_449_; 
v_w_446_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_w_446_);
v_start_447_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_start_447_);
v_expr_448_ = lean_ctor_get(v___x_386_, 3);
lean_inc_ref(v_expr_448_);
lean_dec_ref_known(v___x_386_, 4);
lean_inc(v_w_36_);
v___x_449_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_446_, v_start_447_, v_w_36_, v_expr_448_);
v_lhs_383_ = v___x_449_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 3:
{
lean_object* v_lhs_450_; uint8_t v_op_451_; lean_object* v_rhs_452_; lean_object* v___x_453_; 
v_lhs_450_ = lean_ctor_get(v___x_386_, 1);
lean_inc_ref(v_lhs_450_);
v_op_451_ = lean_ctor_get_uint8(v___x_386_, sizeof(void*)*3 + 8);
v_rhs_452_ = lean_ctor_get(v___x_386_, 2);
lean_inc_ref(v_rhs_452_);
lean_dec_ref_known(v___x_386_, 3);
lean_inc(v_w_36_);
v___x_453_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_450_, v_op_451_, v_rhs_452_);
v_lhs_383_ = v___x_453_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 4:
{
lean_object* v_op_454_; lean_object* v_operand_455_; lean_object* v___x_456_; 
v_op_454_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_op_454_);
v_operand_455_ = lean_ctor_get(v___x_386_, 2);
lean_inc_ref(v_operand_455_);
lean_dec_ref_known(v___x_386_, 3);
lean_inc(v_w_36_);
v___x_456_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_454_, v_operand_455_);
v_lhs_383_ = v___x_456_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 5:
{
lean_object* v_l_457_; lean_object* v_r_458_; lean_object* v_lhs_459_; lean_object* v_rhs_460_; lean_object* v___x_461_; 
v_l_457_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_l_457_);
v_r_458_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_r_458_);
v_lhs_459_ = lean_ctor_get(v___x_386_, 3);
lean_inc_ref(v_lhs_459_);
v_rhs_460_ = lean_ctor_get(v___x_386_, 4);
lean_inc_ref(v_rhs_460_);
lean_dec_ref_known(v___x_386_, 5);
lean_inc(v_w_36_);
v___x_461_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_457_, v_r_458_, v_w_36_, v_lhs_459_, v_rhs_460_);
v_lhs_383_ = v___x_461_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 6:
{
lean_object* v_w_462_; lean_object* v_n_463_; lean_object* v_expr_464_; lean_object* v___x_465_; 
v_w_462_ = lean_ctor_get(v___x_386_, 0);
lean_inc(v_w_462_);
v_n_463_ = lean_ctor_get(v___x_386_, 2);
lean_inc(v_n_463_);
v_expr_464_ = lean_ctor_get(v___x_386_, 3);
lean_inc_ref(v_expr_464_);
lean_dec_ref_known(v___x_386_, 4);
lean_inc(v_w_36_);
v___x_465_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_462_, v_w_36_, v_n_463_, v_expr_464_);
v_lhs_383_ = v___x_465_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 7:
{
lean_object* v_n_466_; lean_object* v_lhs_467_; lean_object* v_rhs_468_; lean_object* v___x_469_; 
v_n_466_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_n_466_);
v_lhs_467_ = lean_ctor_get(v___x_386_, 2);
lean_inc_ref(v_lhs_467_);
v_rhs_468_ = lean_ctor_get(v___x_386_, 3);
lean_inc_ref(v_rhs_468_);
lean_dec_ref_known(v___x_386_, 4);
lean_inc(v_w_36_);
v___x_469_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_466_, v_lhs_467_, v_rhs_468_);
v_lhs_383_ = v___x_469_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
case 8:
{
lean_object* v_n_470_; lean_object* v_lhs_471_; lean_object* v_rhs_472_; lean_object* v___x_473_; 
v_n_470_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_n_470_);
v_lhs_471_ = lean_ctor_get(v___x_386_, 2);
lean_inc_ref(v_lhs_471_);
v_rhs_472_ = lean_ctor_get(v___x_386_, 3);
lean_inc_ref(v_rhs_472_);
lean_dec_ref_known(v___x_386_, 4);
lean_inc(v_w_36_);
v___x_473_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_470_, v_lhs_471_, v_rhs_472_);
v_lhs_383_ = v___x_473_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
default: 
{
lean_object* v_n_474_; lean_object* v_lhs_475_; lean_object* v_rhs_476_; lean_object* v___x_477_; 
v_n_474_ = lean_ctor_get(v___x_386_, 1);
lean_inc(v_n_474_);
v_lhs_475_ = lean_ctor_get(v___x_386_, 2);
lean_inc_ref(v_lhs_475_);
v_rhs_476_ = lean_ctor_get(v___x_386_, 3);
lean_inc_ref(v_rhs_476_);
lean_dec_ref_known(v___x_386_, 4);
lean_inc(v_w_36_);
v___x_477_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_474_, v_lhs_475_, v_rhs_476_);
v_lhs_383_ = v___x_477_;
v_rhs_384_ = v___x_387_;
goto v___jp_382_;
}
}
v___jp_382_:
{
lean_object* v___x_385_; 
v___x_385_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_379_, v_lhs_383_, v_rhs_384_);
return v___x_385_;
}
}
case 8:
{
lean_object* v_n_478_; lean_object* v_lhs_479_; lean_object* v_rhs_480_; lean_object* v_lhs_482_; lean_object* v_rhs_483_; lean_object* v___x_485_; lean_object* v___x_486_; 
v_n_478_ = lean_ctor_get(v_expr_37_, 1);
lean_inc_n(v_n_478_, 2);
v_lhs_479_ = lean_ctor_get(v_expr_37_, 2);
lean_inc_ref(v_lhs_479_);
v_rhs_480_ = lean_ctor_get(v_expr_37_, 3);
lean_inc_ref(v_rhs_480_);
lean_dec_ref_known(v_expr_37_, 4);
lean_inc(v_w_36_);
lean_inc_ref(v_inst_35_);
v___x_485_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_lhs_479_, v_a_38_, v_a_39_);
v___x_486_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_n_478_, v_rhs_480_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_485_))
{
case 0:
{
lean_object* v_idx_487_; lean_object* v___x_488_; 
v_idx_487_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_idx_487_);
lean_dec_ref_known(v___x_485_, 2);
lean_inc(v_w_36_);
v___x_488_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_487_);
v_lhs_482_ = v___x_488_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 1:
{
switch(lean_obj_tag(v___x_486_))
{
case 0:
{
lean_object* v_val_489_; lean_object* v_idx_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v_val_489_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_489_);
lean_dec_ref_known(v___x_485_, 2);
v_idx_490_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_idx_490_);
lean_dec_ref_known(v___x_486_, 2);
lean_inc(v_w_36_);
v___x_491_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_489_);
lean_inc(v_n_478_);
v___x_492_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_n_478_, v_idx_490_);
v_lhs_482_ = v___x_491_;
v_rhs_483_ = v___x_492_;
goto v___jp_481_;
}
case 1:
{
lean_object* v_val_493_; lean_object* v_val_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
lean_dec(v_n_478_);
v_val_493_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_493_);
lean_dec_ref_known(v___x_485_, 2);
v_val_494_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_val_494_);
lean_dec_ref_known(v___x_486_, 2);
v___x_495_ = lean_nat_shiftr(v_val_493_, v_val_494_);
lean_dec(v_val_494_);
lean_dec(v_val_493_);
v___x_496_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_495_);
return v___x_496_;
}
case 2:
{
lean_object* v_val_497_; lean_object* v_w_498_; lean_object* v_start_499_; lean_object* v_expr_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v_val_497_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_497_);
lean_dec_ref_known(v___x_485_, 2);
v_w_498_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_w_498_);
v_start_499_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_start_499_);
v_expr_500_ = lean_ctor_get(v___x_486_, 3);
lean_inc_ref(v_expr_500_);
lean_dec_ref_known(v___x_486_, 4);
lean_inc(v_w_36_);
v___x_501_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_497_);
lean_inc(v_n_478_);
v___x_502_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_498_, v_start_499_, v_n_478_, v_expr_500_);
v_lhs_482_ = v___x_501_;
v_rhs_483_ = v___x_502_;
goto v___jp_481_;
}
case 3:
{
lean_object* v_val_503_; lean_object* v_lhs_504_; uint8_t v_op_505_; lean_object* v_rhs_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v_val_503_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_503_);
lean_dec_ref_known(v___x_485_, 2);
v_lhs_504_ = lean_ctor_get(v___x_486_, 1);
lean_inc_ref(v_lhs_504_);
v_op_505_ = lean_ctor_get_uint8(v___x_486_, sizeof(void*)*3 + 8);
v_rhs_506_ = lean_ctor_get(v___x_486_, 2);
lean_inc_ref(v_rhs_506_);
lean_dec_ref_known(v___x_486_, 3);
lean_inc(v_w_36_);
v___x_507_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_503_);
lean_inc(v_n_478_);
v___x_508_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_n_478_, v_lhs_504_, v_op_505_, v_rhs_506_);
v_lhs_482_ = v___x_507_;
v_rhs_483_ = v___x_508_;
goto v___jp_481_;
}
case 4:
{
lean_object* v_val_509_; lean_object* v_op_510_; lean_object* v_operand_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v_val_509_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_509_);
lean_dec_ref_known(v___x_485_, 2);
v_op_510_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_op_510_);
v_operand_511_ = lean_ctor_get(v___x_486_, 2);
lean_inc_ref(v_operand_511_);
lean_dec_ref_known(v___x_486_, 3);
lean_inc(v_w_36_);
v___x_512_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_509_);
lean_inc(v_n_478_);
v___x_513_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_n_478_, v_op_510_, v_operand_511_);
v_lhs_482_ = v___x_512_;
v_rhs_483_ = v___x_513_;
goto v___jp_481_;
}
case 5:
{
lean_object* v_val_514_; lean_object* v_l_515_; lean_object* v_r_516_; lean_object* v_lhs_517_; lean_object* v_rhs_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v_val_514_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_514_);
lean_dec_ref_known(v___x_485_, 2);
v_l_515_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_l_515_);
v_r_516_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_r_516_);
v_lhs_517_ = lean_ctor_get(v___x_486_, 3);
lean_inc_ref(v_lhs_517_);
v_rhs_518_ = lean_ctor_get(v___x_486_, 4);
lean_inc_ref(v_rhs_518_);
lean_dec_ref_known(v___x_486_, 5);
lean_inc(v_w_36_);
v___x_519_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_514_);
lean_inc(v_n_478_);
v___x_520_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_515_, v_r_516_, v_n_478_, v_lhs_517_, v_rhs_518_);
v_lhs_482_ = v___x_519_;
v_rhs_483_ = v___x_520_;
goto v___jp_481_;
}
case 6:
{
lean_object* v_val_521_; lean_object* v_w_522_; lean_object* v_n_523_; lean_object* v_expr_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_val_521_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_521_);
lean_dec_ref_known(v___x_485_, 2);
v_w_522_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_w_522_);
v_n_523_ = lean_ctor_get(v___x_486_, 2);
lean_inc(v_n_523_);
v_expr_524_ = lean_ctor_get(v___x_486_, 3);
lean_inc_ref(v_expr_524_);
lean_dec_ref_known(v___x_486_, 4);
lean_inc(v_w_36_);
v___x_525_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_521_);
lean_inc(v_n_478_);
v___x_526_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_522_, v_n_478_, v_n_523_, v_expr_524_);
v_lhs_482_ = v___x_525_;
v_rhs_483_ = v___x_526_;
goto v___jp_481_;
}
case 7:
{
lean_object* v_val_527_; lean_object* v_n_528_; lean_object* v_lhs_529_; lean_object* v_rhs_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v_val_527_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_527_);
lean_dec_ref_known(v___x_485_, 2);
v_n_528_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_n_528_);
v_lhs_529_ = lean_ctor_get(v___x_486_, 2);
lean_inc_ref(v_lhs_529_);
v_rhs_530_ = lean_ctor_get(v___x_486_, 3);
lean_inc_ref(v_rhs_530_);
lean_dec_ref_known(v___x_486_, 4);
lean_inc(v_w_36_);
v___x_531_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_527_);
lean_inc(v_n_478_);
v___x_532_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_n_478_, v_n_528_, v_lhs_529_, v_rhs_530_);
v_lhs_482_ = v___x_531_;
v_rhs_483_ = v___x_532_;
goto v___jp_481_;
}
case 8:
{
lean_object* v_val_533_; lean_object* v_n_534_; lean_object* v_lhs_535_; lean_object* v_rhs_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v_val_533_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_533_);
lean_dec_ref_known(v___x_485_, 2);
v_n_534_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_n_534_);
v_lhs_535_ = lean_ctor_get(v___x_486_, 2);
lean_inc_ref(v_lhs_535_);
v_rhs_536_ = lean_ctor_get(v___x_486_, 3);
lean_inc_ref(v_rhs_536_);
lean_dec_ref_known(v___x_486_, 4);
lean_inc(v_w_36_);
v___x_537_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_533_);
lean_inc(v_n_478_);
v___x_538_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_n_478_, v_n_534_, v_lhs_535_, v_rhs_536_);
v_lhs_482_ = v___x_537_;
v_rhs_483_ = v___x_538_;
goto v___jp_481_;
}
default: 
{
lean_object* v_val_539_; lean_object* v_n_540_; lean_object* v_lhs_541_; lean_object* v_rhs_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v_val_539_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_val_539_);
lean_dec_ref_known(v___x_485_, 2);
v_n_540_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_n_540_);
v_lhs_541_ = lean_ctor_get(v___x_486_, 2);
lean_inc_ref(v_lhs_541_);
v_rhs_542_ = lean_ctor_get(v___x_486_, 3);
lean_inc_ref(v_rhs_542_);
lean_dec_ref_known(v___x_486_, 4);
lean_inc(v_w_36_);
v___x_543_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_539_);
lean_inc(v_n_478_);
v___x_544_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_n_478_, v_n_540_, v_lhs_541_, v_rhs_542_);
v_lhs_482_ = v___x_543_;
v_rhs_483_ = v___x_544_;
goto v___jp_481_;
}
}
}
case 2:
{
lean_object* v_w_545_; lean_object* v_start_546_; lean_object* v_expr_547_; lean_object* v___x_548_; 
v_w_545_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_w_545_);
v_start_546_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_start_546_);
v_expr_547_ = lean_ctor_get(v___x_485_, 3);
lean_inc_ref(v_expr_547_);
lean_dec_ref_known(v___x_485_, 4);
lean_inc(v_w_36_);
v___x_548_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_545_, v_start_546_, v_w_36_, v_expr_547_);
v_lhs_482_ = v___x_548_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 3:
{
lean_object* v_lhs_549_; uint8_t v_op_550_; lean_object* v_rhs_551_; lean_object* v___x_552_; 
v_lhs_549_ = lean_ctor_get(v___x_485_, 1);
lean_inc_ref(v_lhs_549_);
v_op_550_ = lean_ctor_get_uint8(v___x_485_, sizeof(void*)*3 + 8);
v_rhs_551_ = lean_ctor_get(v___x_485_, 2);
lean_inc_ref(v_rhs_551_);
lean_dec_ref_known(v___x_485_, 3);
lean_inc(v_w_36_);
v___x_552_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_549_, v_op_550_, v_rhs_551_);
v_lhs_482_ = v___x_552_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 4:
{
lean_object* v_op_553_; lean_object* v_operand_554_; lean_object* v___x_555_; 
v_op_553_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_op_553_);
v_operand_554_ = lean_ctor_get(v___x_485_, 2);
lean_inc_ref(v_operand_554_);
lean_dec_ref_known(v___x_485_, 3);
lean_inc(v_w_36_);
v___x_555_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_553_, v_operand_554_);
v_lhs_482_ = v___x_555_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 5:
{
lean_object* v_l_556_; lean_object* v_r_557_; lean_object* v_lhs_558_; lean_object* v_rhs_559_; lean_object* v___x_560_; 
v_l_556_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_l_556_);
v_r_557_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_r_557_);
v_lhs_558_ = lean_ctor_get(v___x_485_, 3);
lean_inc_ref(v_lhs_558_);
v_rhs_559_ = lean_ctor_get(v___x_485_, 4);
lean_inc_ref(v_rhs_559_);
lean_dec_ref_known(v___x_485_, 5);
lean_inc(v_w_36_);
v___x_560_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_556_, v_r_557_, v_w_36_, v_lhs_558_, v_rhs_559_);
v_lhs_482_ = v___x_560_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 6:
{
lean_object* v_w_561_; lean_object* v_n_562_; lean_object* v_expr_563_; lean_object* v___x_564_; 
v_w_561_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_w_561_);
v_n_562_ = lean_ctor_get(v___x_485_, 2);
lean_inc(v_n_562_);
v_expr_563_ = lean_ctor_get(v___x_485_, 3);
lean_inc_ref(v_expr_563_);
lean_dec_ref_known(v___x_485_, 4);
lean_inc(v_w_36_);
v___x_564_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_561_, v_w_36_, v_n_562_, v_expr_563_);
v_lhs_482_ = v___x_564_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 7:
{
lean_object* v_n_565_; lean_object* v_lhs_566_; lean_object* v_rhs_567_; lean_object* v___x_568_; 
v_n_565_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_n_565_);
v_lhs_566_ = lean_ctor_get(v___x_485_, 2);
lean_inc_ref(v_lhs_566_);
v_rhs_567_ = lean_ctor_get(v___x_485_, 3);
lean_inc_ref(v_rhs_567_);
lean_dec_ref_known(v___x_485_, 4);
lean_inc(v_w_36_);
v___x_568_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_565_, v_lhs_566_, v_rhs_567_);
v_lhs_482_ = v___x_568_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
case 8:
{
lean_object* v_n_569_; lean_object* v_lhs_570_; lean_object* v_rhs_571_; lean_object* v___x_572_; 
v_n_569_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_n_569_);
v_lhs_570_ = lean_ctor_get(v___x_485_, 2);
lean_inc_ref(v_lhs_570_);
v_rhs_571_ = lean_ctor_get(v___x_485_, 3);
lean_inc_ref(v_rhs_571_);
lean_dec_ref_known(v___x_485_, 4);
lean_inc(v_w_36_);
v___x_572_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_569_, v_lhs_570_, v_rhs_571_);
v_lhs_482_ = v___x_572_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
default: 
{
lean_object* v_n_573_; lean_object* v_lhs_574_; lean_object* v_rhs_575_; lean_object* v___x_576_; 
v_n_573_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_n_573_);
v_lhs_574_ = lean_ctor_get(v___x_485_, 2);
lean_inc_ref(v_lhs_574_);
v_rhs_575_ = lean_ctor_get(v___x_485_, 3);
lean_inc_ref(v_rhs_575_);
lean_dec_ref_known(v___x_485_, 4);
lean_inc(v_w_36_);
v___x_576_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_573_, v_lhs_574_, v_rhs_575_);
v_lhs_482_ = v___x_576_;
v_rhs_483_ = v___x_486_;
goto v___jp_481_;
}
}
v___jp_481_:
{
lean_object* v___x_484_; 
v___x_484_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_478_, v_lhs_482_, v_rhs_483_);
return v___x_484_;
}
}
default: 
{
lean_object* v_n_577_; lean_object* v_lhs_578_; lean_object* v_rhs_579_; lean_object* v_lhs_581_; lean_object* v_rhs_582_; lean_object* v___x_584_; lean_object* v___x_585_; 
v_n_577_ = lean_ctor_get(v_expr_37_, 1);
lean_inc_n(v_n_577_, 2);
v_lhs_578_ = lean_ctor_get(v_expr_37_, 2);
lean_inc_ref(v_lhs_578_);
v_rhs_579_ = lean_ctor_get(v_expr_37_, 3);
lean_inc_ref(v_rhs_579_);
lean_dec_ref_known(v_expr_37_, 4);
lean_inc(v_w_36_);
lean_inc_ref(v_inst_35_);
v___x_584_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_w_36_, v_lhs_578_, v_a_38_, v_a_39_);
v___x_585_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_35_, v_n_577_, v_rhs_579_, v_a_38_, v_a_39_);
switch(lean_obj_tag(v___x_584_))
{
case 0:
{
lean_object* v_idx_586_; lean_object* v___x_587_; 
v_idx_586_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_idx_586_);
lean_dec_ref_known(v___x_584_, 2);
lean_inc(v_w_36_);
v___x_587_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_36_, v_idx_586_);
v_lhs_581_ = v___x_587_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 1:
{
switch(lean_obj_tag(v___x_585_))
{
case 0:
{
lean_object* v_val_588_; lean_object* v_idx_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v_val_588_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_588_);
lean_dec_ref_known(v___x_584_, 2);
v_idx_589_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_idx_589_);
lean_dec_ref_known(v___x_585_, 2);
lean_inc(v_w_36_);
v___x_590_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_588_);
lean_inc(v_n_577_);
v___x_591_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_n_577_, v_idx_589_);
v_lhs_581_ = v___x_590_;
v_rhs_582_ = v___x_591_;
goto v___jp_580_;
}
case 1:
{
lean_object* v_val_592_; lean_object* v_val_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
lean_dec(v_n_577_);
v_val_592_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_592_);
lean_dec_ref_known(v___x_584_, 2);
v_val_593_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_val_593_);
lean_dec_ref_known(v___x_585_, 2);
v___x_594_ = l_BitVec_sshiftRight(v_w_36_, v_val_592_, v_val_593_);
lean_dec(v_val_593_);
v___x_595_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v___x_594_);
return v___x_595_;
}
case 2:
{
lean_object* v_val_596_; lean_object* v_w_597_; lean_object* v_start_598_; lean_object* v_expr_599_; lean_object* v___x_600_; lean_object* v___x_601_; 
v_val_596_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_596_);
lean_dec_ref_known(v___x_584_, 2);
v_w_597_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_w_597_);
v_start_598_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_start_598_);
v_expr_599_ = lean_ctor_get(v___x_585_, 3);
lean_inc_ref(v_expr_599_);
lean_dec_ref_known(v___x_585_, 4);
lean_inc(v_w_36_);
v___x_600_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_596_);
lean_inc(v_n_577_);
v___x_601_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_597_, v_start_598_, v_n_577_, v_expr_599_);
v_lhs_581_ = v___x_600_;
v_rhs_582_ = v___x_601_;
goto v___jp_580_;
}
case 3:
{
lean_object* v_val_602_; lean_object* v_lhs_603_; uint8_t v_op_604_; lean_object* v_rhs_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v_val_602_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_602_);
lean_dec_ref_known(v___x_584_, 2);
v_lhs_603_ = lean_ctor_get(v___x_585_, 1);
lean_inc_ref(v_lhs_603_);
v_op_604_ = lean_ctor_get_uint8(v___x_585_, sizeof(void*)*3 + 8);
v_rhs_605_ = lean_ctor_get(v___x_585_, 2);
lean_inc_ref(v_rhs_605_);
lean_dec_ref_known(v___x_585_, 3);
lean_inc(v_w_36_);
v___x_606_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_602_);
lean_inc(v_n_577_);
v___x_607_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_n_577_, v_lhs_603_, v_op_604_, v_rhs_605_);
v_lhs_581_ = v___x_606_;
v_rhs_582_ = v___x_607_;
goto v___jp_580_;
}
case 4:
{
lean_object* v_val_608_; lean_object* v_op_609_; lean_object* v_operand_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v_val_608_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_608_);
lean_dec_ref_known(v___x_584_, 2);
v_op_609_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_op_609_);
v_operand_610_ = lean_ctor_get(v___x_585_, 2);
lean_inc_ref(v_operand_610_);
lean_dec_ref_known(v___x_585_, 3);
lean_inc(v_w_36_);
v___x_611_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_608_);
lean_inc(v_n_577_);
v___x_612_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_n_577_, v_op_609_, v_operand_610_);
v_lhs_581_ = v___x_611_;
v_rhs_582_ = v___x_612_;
goto v___jp_580_;
}
case 5:
{
lean_object* v_val_613_; lean_object* v_l_614_; lean_object* v_r_615_; lean_object* v_lhs_616_; lean_object* v_rhs_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v_val_613_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_613_);
lean_dec_ref_known(v___x_584_, 2);
v_l_614_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_l_614_);
v_r_615_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_r_615_);
v_lhs_616_ = lean_ctor_get(v___x_585_, 3);
lean_inc_ref(v_lhs_616_);
v_rhs_617_ = lean_ctor_get(v___x_585_, 4);
lean_inc_ref(v_rhs_617_);
lean_dec_ref_known(v___x_585_, 5);
lean_inc(v_w_36_);
v___x_618_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_613_);
lean_inc(v_n_577_);
v___x_619_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_614_, v_r_615_, v_n_577_, v_lhs_616_, v_rhs_617_);
v_lhs_581_ = v___x_618_;
v_rhs_582_ = v___x_619_;
goto v___jp_580_;
}
case 6:
{
lean_object* v_val_620_; lean_object* v_w_621_; lean_object* v_n_622_; lean_object* v_expr_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v_val_620_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_620_);
lean_dec_ref_known(v___x_584_, 2);
v_w_621_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_w_621_);
v_n_622_ = lean_ctor_get(v___x_585_, 2);
lean_inc(v_n_622_);
v_expr_623_ = lean_ctor_get(v___x_585_, 3);
lean_inc_ref(v_expr_623_);
lean_dec_ref_known(v___x_585_, 4);
lean_inc(v_w_36_);
v___x_624_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_620_);
lean_inc(v_n_577_);
v___x_625_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_621_, v_n_577_, v_n_622_, v_expr_623_);
v_lhs_581_ = v___x_624_;
v_rhs_582_ = v___x_625_;
goto v___jp_580_;
}
case 7:
{
lean_object* v_val_626_; lean_object* v_n_627_; lean_object* v_lhs_628_; lean_object* v_rhs_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_val_626_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_626_);
lean_dec_ref_known(v___x_584_, 2);
v_n_627_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_n_627_);
v_lhs_628_ = lean_ctor_get(v___x_585_, 2);
lean_inc_ref(v_lhs_628_);
v_rhs_629_ = lean_ctor_get(v___x_585_, 3);
lean_inc_ref(v_rhs_629_);
lean_dec_ref_known(v___x_585_, 4);
lean_inc(v_w_36_);
v___x_630_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_626_);
lean_inc(v_n_577_);
v___x_631_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_n_577_, v_n_627_, v_lhs_628_, v_rhs_629_);
v_lhs_581_ = v___x_630_;
v_rhs_582_ = v___x_631_;
goto v___jp_580_;
}
case 8:
{
lean_object* v_val_632_; lean_object* v_n_633_; lean_object* v_lhs_634_; lean_object* v_rhs_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v_val_632_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_632_);
lean_dec_ref_known(v___x_584_, 2);
v_n_633_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_n_633_);
v_lhs_634_ = lean_ctor_get(v___x_585_, 2);
lean_inc_ref(v_lhs_634_);
v_rhs_635_ = lean_ctor_get(v___x_585_, 3);
lean_inc_ref(v_rhs_635_);
lean_dec_ref_known(v___x_585_, 4);
lean_inc(v_w_36_);
v___x_636_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_632_);
lean_inc(v_n_577_);
v___x_637_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_n_577_, v_n_633_, v_lhs_634_, v_rhs_635_);
v_lhs_581_ = v___x_636_;
v_rhs_582_ = v___x_637_;
goto v___jp_580_;
}
default: 
{
lean_object* v_val_638_; lean_object* v_n_639_; lean_object* v_lhs_640_; lean_object* v_rhs_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v_val_638_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_val_638_);
lean_dec_ref_known(v___x_584_, 2);
v_n_639_ = lean_ctor_get(v___x_585_, 1);
lean_inc(v_n_639_);
v_lhs_640_ = lean_ctor_get(v___x_585_, 2);
lean_inc_ref(v_lhs_640_);
v_rhs_641_ = lean_ctor_get(v___x_585_, 3);
lean_inc_ref(v_rhs_641_);
lean_dec_ref_known(v___x_585_, 4);
lean_inc(v_w_36_);
v___x_642_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_36_, v_val_638_);
lean_inc(v_n_577_);
v___x_643_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_n_577_, v_n_639_, v_lhs_640_, v_rhs_641_);
v_lhs_581_ = v___x_642_;
v_rhs_582_ = v___x_643_;
goto v___jp_580_;
}
}
}
case 2:
{
lean_object* v_w_644_; lean_object* v_start_645_; lean_object* v_expr_646_; lean_object* v___x_647_; 
v_w_644_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_w_644_);
v_start_645_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_start_645_);
v_expr_646_ = lean_ctor_get(v___x_584_, 3);
lean_inc_ref(v_expr_646_);
lean_dec_ref_known(v___x_584_, 4);
lean_inc(v_w_36_);
v___x_647_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_644_, v_start_645_, v_w_36_, v_expr_646_);
v_lhs_581_ = v___x_647_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 3:
{
lean_object* v_lhs_648_; uint8_t v_op_649_; lean_object* v_rhs_650_; lean_object* v___x_651_; 
v_lhs_648_ = lean_ctor_get(v___x_584_, 1);
lean_inc_ref(v_lhs_648_);
v_op_649_ = lean_ctor_get_uint8(v___x_584_, sizeof(void*)*3 + 8);
v_rhs_650_ = lean_ctor_get(v___x_584_, 2);
lean_inc_ref(v_rhs_650_);
lean_dec_ref_known(v___x_584_, 3);
lean_inc(v_w_36_);
v___x_651_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_36_, v_lhs_648_, v_op_649_, v_rhs_650_);
v_lhs_581_ = v___x_651_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 4:
{
lean_object* v_op_652_; lean_object* v_operand_653_; lean_object* v___x_654_; 
v_op_652_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_op_652_);
v_operand_653_ = lean_ctor_get(v___x_584_, 2);
lean_inc_ref(v_operand_653_);
lean_dec_ref_known(v___x_584_, 3);
lean_inc(v_w_36_);
v___x_654_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_36_, v_op_652_, v_operand_653_);
v_lhs_581_ = v___x_654_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 5:
{
lean_object* v_l_655_; lean_object* v_r_656_; lean_object* v_lhs_657_; lean_object* v_rhs_658_; lean_object* v___x_659_; 
v_l_655_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_l_655_);
v_r_656_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_r_656_);
v_lhs_657_ = lean_ctor_get(v___x_584_, 3);
lean_inc_ref(v_lhs_657_);
v_rhs_658_ = lean_ctor_get(v___x_584_, 4);
lean_inc_ref(v_rhs_658_);
lean_dec_ref_known(v___x_584_, 5);
lean_inc(v_w_36_);
v___x_659_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_655_, v_r_656_, v_w_36_, v_lhs_657_, v_rhs_658_);
v_lhs_581_ = v___x_659_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 6:
{
lean_object* v_w_660_; lean_object* v_n_661_; lean_object* v_expr_662_; lean_object* v___x_663_; 
v_w_660_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_w_660_);
v_n_661_ = lean_ctor_get(v___x_584_, 2);
lean_inc(v_n_661_);
v_expr_662_ = lean_ctor_get(v___x_584_, 3);
lean_inc_ref(v_expr_662_);
lean_dec_ref_known(v___x_584_, 4);
lean_inc(v_w_36_);
v___x_663_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_660_, v_w_36_, v_n_661_, v_expr_662_);
v_lhs_581_ = v___x_663_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 7:
{
lean_object* v_n_664_; lean_object* v_lhs_665_; lean_object* v_rhs_666_; lean_object* v___x_667_; 
v_n_664_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_n_664_);
v_lhs_665_ = lean_ctor_get(v___x_584_, 2);
lean_inc_ref(v_lhs_665_);
v_rhs_666_ = lean_ctor_get(v___x_584_, 3);
lean_inc_ref(v_rhs_666_);
lean_dec_ref_known(v___x_584_, 4);
lean_inc(v_w_36_);
v___x_667_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_36_, v_n_664_, v_lhs_665_, v_rhs_666_);
v_lhs_581_ = v___x_667_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
case 8:
{
lean_object* v_n_668_; lean_object* v_lhs_669_; lean_object* v_rhs_670_; lean_object* v___x_671_; 
v_n_668_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_n_668_);
v_lhs_669_ = lean_ctor_get(v___x_584_, 2);
lean_inc_ref(v_lhs_669_);
v_rhs_670_ = lean_ctor_get(v___x_584_, 3);
lean_inc_ref(v_rhs_670_);
lean_dec_ref_known(v___x_584_, 4);
lean_inc(v_w_36_);
v___x_671_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_36_, v_n_668_, v_lhs_669_, v_rhs_670_);
v_lhs_581_ = v___x_671_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
default: 
{
lean_object* v_n_672_; lean_object* v_lhs_673_; lean_object* v_rhs_674_; lean_object* v___x_675_; 
v_n_672_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_n_672_);
v_lhs_673_ = lean_ctor_get(v___x_584_, 2);
lean_inc_ref(v_lhs_673_);
v_rhs_674_ = lean_ctor_get(v___x_584_, 3);
lean_inc_ref(v_rhs_674_);
lean_dec_ref_known(v___x_584_, 4);
lean_inc(v_w_36_);
v___x_675_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_672_, v_lhs_673_, v_rhs_674_);
v_lhs_581_ = v___x_675_;
v_rhs_582_ = v___x_585_;
goto v___jp_580_;
}
}
v___jp_580_:
{
lean_object* v___x_583_; 
v___x_583_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_36_, v_n_577_, v_lhs_581_, v_rhs_582_);
return v___x_583_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(lean_object* v_inst_676_, lean_object* v_w_677_, lean_object* v_expr_678_, lean_object* v_a_679_, lean_object* v_a_680_){
_start:
{
lean_object* v___f_682_; lean_object* v_key_683_; lean_object* v___x_684_; lean_object* v_exprMap_685_; lean_object* v___f_686_; lean_object* v___x_687_; 
v___f_682_ = ((lean_object*)(l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__0));
lean_inc_ref(v_expr_678_);
lean_inc(v_w_677_);
v_key_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_key_683_, 0, v_w_677_);
lean_ctor_set(v_key_683_, 1, v_expr_678_);
v___x_684_ = lean_st_ref_get(v_a_680_);
v_exprMap_685_ = lean_ctor_get(v___x_684_, 0);
lean_inc_ref(v_exprMap_685_);
lean_dec(v___x_684_);
v___f_686_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___closed__1);
lean_inc_ref(v_key_683_);
v___x_687_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(v___f_686_, v___f_682_, v_exprMap_685_, v_key_683_);
lean_dec_ref(v_exprMap_685_);
if (lean_obj_tag(v___x_687_) == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v_exprMap_690_; lean_object* v_logicalMap_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_700_; 
v___x_688_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg(v_inst_676_, v_w_677_, v_expr_678_, v_a_679_, v_a_680_);
v___x_689_ = lean_st_ref_take(v_a_680_);
v_exprMap_690_ = lean_ctor_get(v___x_689_, 0);
v_logicalMap_691_ = lean_ctor_get(v___x_689_, 1);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_689_);
if (v_isSharedCheck_700_ == 0)
{
v___x_693_ = v___x_689_;
v_isShared_694_ = v_isSharedCheck_700_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_logicalMap_691_);
lean_inc(v_exprMap_690_);
lean_dec(v___x_689_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_700_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_695_; lean_object* v___x_697_; 
lean_inc_ref(v___x_688_);
v___x_695_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_686_, v___f_682_, v_exprMap_690_, v_key_683_, v___x_688_);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 0, v___x_695_);
v___x_697_ = v___x_693_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_logicalMap_691_);
v___x_697_ = v_reuseFailAlloc_699_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; 
v___x_698_ = lean_st_ref_put(v_a_680_, v___x_697_);
return v___x_688_;
}
}
}
else
{
lean_object* v_val_701_; 
lean_dec_ref_known(v_key_683_, 2);
lean_dec_ref(v_expr_678_);
lean_dec(v_w_677_);
lean_dec_ref(v_inst_676_);
v_val_701_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_val_701_);
lean_dec_ref_known(v___x_687_, 1);
return v_val_701_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg___boxed(lean_object* v_inst_702_, lean_object* v_w_703_, lean_object* v_expr_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_702_, v_w_703_, v_expr_704_, v_a_705_, v_a_706_);
lean_dec(v_a_706_);
lean_dec(v_a_705_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg___boxed(lean_object* v_inst_709_, lean_object* v_w_710_, lean_object* v_expr_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg(v_inst_709_, v_w_710_, v_expr_711_, v_a_712_, v_a_713_);
lean_dec(v_a_713_);
lean_dec(v_a_712_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go(lean_object* v_00_u03b1_716_, lean_object* v_inst_717_, lean_object* v_00_u03c3_718_, lean_object* v_w_719_, lean_object* v_expr_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
lean_object* v___x_724_; 
v___x_724_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___redArg(v_inst_717_, v_w_719_, v_expr_720_, v_a_721_, v_a_722_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go___boxed(lean_object* v_00_u03b1_725_, lean_object* v_inst_726_, lean_object* v_00_u03c3_727_, lean_object* v_w_728_, lean_object* v_expr_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM_go(v_00_u03b1_725_, v_inst_726_, v_00_u03c3_727_, v_w_728_, v_expr_729_, v_a_730_, v_a_731_);
lean_dec(v_a_731_);
lean_dec(v_a_730_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM(lean_object* v_00_u03b1_734_, lean_object* v_inst_735_, lean_object* v_w_736_, lean_object* v_00_u03c3_737_, lean_object* v_expr_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_735_, v_w_736_, v_expr_738_, v_a_739_, v_a_740_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___boxed(lean_object* v_00_u03b1_743_, lean_object* v_inst_744_, lean_object* v_w_745_, lean_object* v_00_u03c3_746_, lean_object* v_expr_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM(v_00_u03b1_743_, v_inst_744_, v_w_745_, v_00_u03c3_746_, v_expr_747_, v_a_748_, v_a_749_);
lean_dec(v_a_749_);
lean_dec(v_a_748_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(lean_object* v_inst_752_, lean_object* v_pred_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
if (lean_obj_tag(v_pred_753_) == 0)
{
lean_object* v_w_757_; lean_object* v_lhs_758_; uint8_t v_op_759_; lean_object* v_rhs_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_863_; 
v_w_757_ = lean_ctor_get(v_pred_753_, 0);
v_lhs_758_ = lean_ctor_get(v_pred_753_, 1);
v_op_759_ = lean_ctor_get_uint8(v_pred_753_, sizeof(void*)*3);
v_rhs_760_ = lean_ctor_get(v_pred_753_, 2);
v_isSharedCheck_863_ = !lean_is_exclusive(v_pred_753_);
if (v_isSharedCheck_863_ == 0)
{
v___x_762_ = v_pred_753_;
v_isShared_763_ = v_isSharedCheck_863_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_rhs_760_);
lean_inc(v_lhs_758_);
lean_inc(v_w_757_);
lean_dec(v_pred_753_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_863_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v_lhs_765_; lean_object* v_rhs_766_; lean_object* v___x_771_; lean_object* v___x_772_; 
lean_inc_n(v_w_757_, 2);
lean_inc_ref(v_inst_752_);
v___x_771_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_752_, v_w_757_, v_lhs_758_, v_a_754_, v_a_755_);
v___x_772_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_752_, v_w_757_, v_rhs_760_, v_a_754_, v_a_755_);
switch(lean_obj_tag(v___x_771_))
{
case 0:
{
lean_object* v_idx_773_; lean_object* v___x_774_; 
v_idx_773_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_idx_773_);
lean_dec_ref_known(v___x_771_, 2);
lean_inc(v_w_757_);
v___x_774_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_757_, v_idx_773_);
v_lhs_765_ = v___x_774_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 1:
{
switch(lean_obj_tag(v___x_772_))
{
case 0:
{
lean_object* v_val_775_; lean_object* v_idx_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v_val_775_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_775_);
lean_dec_ref_known(v___x_771_, 2);
v_idx_776_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_idx_776_);
lean_dec_ref_known(v___x_772_, 2);
lean_inc_n(v_w_757_, 2);
v___x_777_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_775_);
v___x_778_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_757_, v_idx_776_);
v_lhs_765_ = v___x_777_;
v_rhs_766_ = v___x_778_;
goto v___jp_764_;
}
case 1:
{
lean_object* v_val_779_; lean_object* v_val_780_; uint8_t v___x_781_; lean_object* v___x_782_; 
lean_del_object(v___x_762_);
lean_dec(v_w_757_);
v_val_779_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_779_);
lean_dec_ref_known(v___x_771_, 2);
v_val_780_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_val_780_);
lean_dec_ref_known(v___x_772_, 2);
v___x_781_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_op_759_, v_val_779_, v_val_780_);
lean_dec(v_val_780_);
lean_dec(v_val_779_);
v___x_782_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_781_);
return v___x_782_;
}
case 2:
{
lean_object* v_val_783_; lean_object* v_w_784_; lean_object* v_start_785_; lean_object* v_expr_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v_val_783_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_783_);
lean_dec_ref_known(v___x_771_, 2);
v_w_784_ = lean_ctor_get(v___x_772_, 0);
lean_inc(v_w_784_);
v_start_785_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_start_785_);
v_expr_786_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_expr_786_);
lean_dec_ref_known(v___x_772_, 4);
lean_inc_n(v_w_757_, 2);
v___x_787_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_783_);
v___x_788_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_784_, v_start_785_, v_w_757_, v_expr_786_);
v_lhs_765_ = v___x_787_;
v_rhs_766_ = v___x_788_;
goto v___jp_764_;
}
case 3:
{
lean_object* v_val_789_; lean_object* v_lhs_790_; uint8_t v_op_791_; lean_object* v_rhs_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v_val_789_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_789_);
lean_dec_ref_known(v___x_771_, 2);
v_lhs_790_ = lean_ctor_get(v___x_772_, 1);
lean_inc_ref(v_lhs_790_);
v_op_791_ = lean_ctor_get_uint8(v___x_772_, sizeof(void*)*3 + 8);
v_rhs_792_ = lean_ctor_get(v___x_772_, 2);
lean_inc_ref(v_rhs_792_);
lean_dec_ref_known(v___x_772_, 3);
lean_inc_n(v_w_757_, 2);
v___x_793_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_789_);
v___x_794_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_757_, v_lhs_790_, v_op_791_, v_rhs_792_);
v_lhs_765_ = v___x_793_;
v_rhs_766_ = v___x_794_;
goto v___jp_764_;
}
case 4:
{
lean_object* v_val_795_; lean_object* v_op_796_; lean_object* v_operand_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v_val_795_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_795_);
lean_dec_ref_known(v___x_771_, 2);
v_op_796_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_op_796_);
v_operand_797_ = lean_ctor_get(v___x_772_, 2);
lean_inc_ref(v_operand_797_);
lean_dec_ref_known(v___x_772_, 3);
lean_inc_n(v_w_757_, 2);
v___x_798_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_795_);
v___x_799_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_757_, v_op_796_, v_operand_797_);
v_lhs_765_ = v___x_798_;
v_rhs_766_ = v___x_799_;
goto v___jp_764_;
}
case 5:
{
lean_object* v_val_800_; lean_object* v_l_801_; lean_object* v_r_802_; lean_object* v_lhs_803_; lean_object* v_rhs_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_val_800_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_800_);
lean_dec_ref_known(v___x_771_, 2);
v_l_801_ = lean_ctor_get(v___x_772_, 0);
lean_inc(v_l_801_);
v_r_802_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_r_802_);
v_lhs_803_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_lhs_803_);
v_rhs_804_ = lean_ctor_get(v___x_772_, 4);
lean_inc_ref(v_rhs_804_);
lean_dec_ref_known(v___x_772_, 5);
lean_inc_n(v_w_757_, 2);
v___x_805_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_800_);
v___x_806_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_801_, v_r_802_, v_w_757_, v_lhs_803_, v_rhs_804_);
v_lhs_765_ = v___x_805_;
v_rhs_766_ = v___x_806_;
goto v___jp_764_;
}
case 6:
{
lean_object* v_val_807_; lean_object* v_w_808_; lean_object* v_n_809_; lean_object* v_expr_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v_val_807_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_807_);
lean_dec_ref_known(v___x_771_, 2);
v_w_808_ = lean_ctor_get(v___x_772_, 0);
lean_inc(v_w_808_);
v_n_809_ = lean_ctor_get(v___x_772_, 2);
lean_inc(v_n_809_);
v_expr_810_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_expr_810_);
lean_dec_ref_known(v___x_772_, 4);
lean_inc_n(v_w_757_, 2);
v___x_811_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_807_);
v___x_812_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_808_, v_w_757_, v_n_809_, v_expr_810_);
v_lhs_765_ = v___x_811_;
v_rhs_766_ = v___x_812_;
goto v___jp_764_;
}
case 7:
{
lean_object* v_val_813_; lean_object* v_n_814_; lean_object* v_lhs_815_; lean_object* v_rhs_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v_val_813_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_813_);
lean_dec_ref_known(v___x_771_, 2);
v_n_814_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_n_814_);
v_lhs_815_ = lean_ctor_get(v___x_772_, 2);
lean_inc_ref(v_lhs_815_);
v_rhs_816_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_rhs_816_);
lean_dec_ref_known(v___x_772_, 4);
lean_inc_n(v_w_757_, 2);
v___x_817_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_813_);
v___x_818_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_757_, v_n_814_, v_lhs_815_, v_rhs_816_);
v_lhs_765_ = v___x_817_;
v_rhs_766_ = v___x_818_;
goto v___jp_764_;
}
case 8:
{
lean_object* v_val_819_; lean_object* v_n_820_; lean_object* v_lhs_821_; lean_object* v_rhs_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
v_val_819_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_819_);
lean_dec_ref_known(v___x_771_, 2);
v_n_820_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_n_820_);
v_lhs_821_ = lean_ctor_get(v___x_772_, 2);
lean_inc_ref(v_lhs_821_);
v_rhs_822_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_rhs_822_);
lean_dec_ref_known(v___x_772_, 4);
lean_inc_n(v_w_757_, 2);
v___x_823_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_819_);
v___x_824_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_757_, v_n_820_, v_lhs_821_, v_rhs_822_);
v_lhs_765_ = v___x_823_;
v_rhs_766_ = v___x_824_;
goto v___jp_764_;
}
default: 
{
lean_object* v_val_825_; lean_object* v_n_826_; lean_object* v_lhs_827_; lean_object* v_rhs_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v_val_825_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_val_825_);
lean_dec_ref_known(v___x_771_, 2);
v_n_826_ = lean_ctor_get(v___x_772_, 1);
lean_inc(v_n_826_);
v_lhs_827_ = lean_ctor_get(v___x_772_, 2);
lean_inc_ref(v_lhs_827_);
v_rhs_828_ = lean_ctor_get(v___x_772_, 3);
lean_inc_ref(v_rhs_828_);
lean_dec_ref_known(v___x_772_, 4);
lean_inc_n(v_w_757_, 2);
v___x_829_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v_w_757_, v_val_825_);
v___x_830_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_757_, v_n_826_, v_lhs_827_, v_rhs_828_);
v_lhs_765_ = v___x_829_;
v_rhs_766_ = v___x_830_;
goto v___jp_764_;
}
}
}
case 2:
{
lean_object* v_w_831_; lean_object* v_start_832_; lean_object* v_expr_833_; lean_object* v___x_834_; 
v_w_831_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_w_831_);
v_start_832_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_start_832_);
v_expr_833_ = lean_ctor_get(v___x_771_, 3);
lean_inc_ref(v_expr_833_);
lean_dec_ref_known(v___x_771_, 4);
lean_inc(v_w_757_);
v___x_834_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_831_, v_start_832_, v_w_757_, v_expr_833_);
v_lhs_765_ = v___x_834_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 3:
{
lean_object* v_lhs_835_; uint8_t v_op_836_; lean_object* v_rhs_837_; lean_object* v___x_838_; 
v_lhs_835_ = lean_ctor_get(v___x_771_, 1);
lean_inc_ref(v_lhs_835_);
v_op_836_ = lean_ctor_get_uint8(v___x_771_, sizeof(void*)*3 + 8);
v_rhs_837_ = lean_ctor_get(v___x_771_, 2);
lean_inc_ref(v_rhs_837_);
lean_dec_ref_known(v___x_771_, 3);
lean_inc(v_w_757_);
v___x_838_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_757_, v_lhs_835_, v_op_836_, v_rhs_837_);
v_lhs_765_ = v___x_838_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 4:
{
lean_object* v_op_839_; lean_object* v_operand_840_; lean_object* v___x_841_; 
v_op_839_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_op_839_);
v_operand_840_ = lean_ctor_get(v___x_771_, 2);
lean_inc_ref(v_operand_840_);
lean_dec_ref_known(v___x_771_, 3);
lean_inc(v_w_757_);
v___x_841_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_757_, v_op_839_, v_operand_840_);
v_lhs_765_ = v___x_841_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 5:
{
lean_object* v_l_842_; lean_object* v_r_843_; lean_object* v_lhs_844_; lean_object* v_rhs_845_; lean_object* v___x_846_; 
v_l_842_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_l_842_);
v_r_843_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_r_843_);
v_lhs_844_ = lean_ctor_get(v___x_771_, 3);
lean_inc_ref(v_lhs_844_);
v_rhs_845_ = lean_ctor_get(v___x_771_, 4);
lean_inc_ref(v_rhs_845_);
lean_dec_ref_known(v___x_771_, 5);
lean_inc(v_w_757_);
v___x_846_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_842_, v_r_843_, v_w_757_, v_lhs_844_, v_rhs_845_);
v_lhs_765_ = v___x_846_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 6:
{
lean_object* v_w_847_; lean_object* v_n_848_; lean_object* v_expr_849_; lean_object* v___x_850_; 
v_w_847_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_w_847_);
v_n_848_ = lean_ctor_get(v___x_771_, 2);
lean_inc(v_n_848_);
v_expr_849_ = lean_ctor_get(v___x_771_, 3);
lean_inc_ref(v_expr_849_);
lean_dec_ref_known(v___x_771_, 4);
lean_inc(v_w_757_);
v___x_850_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_847_, v_w_757_, v_n_848_, v_expr_849_);
v_lhs_765_ = v___x_850_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 7:
{
lean_object* v_n_851_; lean_object* v_lhs_852_; lean_object* v_rhs_853_; lean_object* v___x_854_; 
v_n_851_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_n_851_);
v_lhs_852_ = lean_ctor_get(v___x_771_, 2);
lean_inc_ref(v_lhs_852_);
v_rhs_853_ = lean_ctor_get(v___x_771_, 3);
lean_inc_ref(v_rhs_853_);
lean_dec_ref_known(v___x_771_, 4);
lean_inc(v_w_757_);
v___x_854_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_757_, v_n_851_, v_lhs_852_, v_rhs_853_);
v_lhs_765_ = v___x_854_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
case 8:
{
lean_object* v_n_855_; lean_object* v_lhs_856_; lean_object* v_rhs_857_; lean_object* v___x_858_; 
v_n_855_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_n_855_);
v_lhs_856_ = lean_ctor_get(v___x_771_, 2);
lean_inc_ref(v_lhs_856_);
v_rhs_857_ = lean_ctor_get(v___x_771_, 3);
lean_inc_ref(v_rhs_857_);
lean_dec_ref_known(v___x_771_, 4);
lean_inc(v_w_757_);
v___x_858_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_757_, v_n_855_, v_lhs_856_, v_rhs_857_);
v_lhs_765_ = v___x_858_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
default: 
{
lean_object* v_n_859_; lean_object* v_lhs_860_; lean_object* v_rhs_861_; lean_object* v___x_862_; 
v_n_859_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_n_859_);
v_lhs_860_ = lean_ctor_get(v___x_771_, 2);
lean_inc_ref(v_lhs_860_);
v_rhs_861_ = lean_ctor_get(v___x_771_, 3);
lean_inc_ref(v_rhs_861_);
lean_dec_ref_known(v___x_771_, 4);
lean_inc(v_w_757_);
v___x_862_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_757_, v_n_859_, v_lhs_860_, v_rhs_861_);
v_lhs_765_ = v___x_862_;
v_rhs_766_ = v___x_772_;
goto v___jp_764_;
}
}
v___jp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 2, v_rhs_766_);
lean_ctor_set(v___x_762_, 1, v_lhs_765_);
v___x_768_ = v___x_762_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_w_757_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_lhs_765_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_rhs_766_);
lean_ctor_set_uint8(v_reuseFailAlloc_770_, sizeof(void*)*3, v_op_759_);
v___x_768_ = v_reuseFailAlloc_770_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
lean_object* v___x_769_; 
v___x_769_ = l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(v___x_768_);
return v___x_769_;
}
}
}
}
else
{
lean_object* v_w_864_; lean_object* v_expr_865_; lean_object* v_idx_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_914_; 
v_w_864_ = lean_ctor_get(v_pred_753_, 0);
v_expr_865_ = lean_ctor_get(v_pred_753_, 1);
v_idx_866_ = lean_ctor_get(v_pred_753_, 2);
v_isSharedCheck_914_ = !lean_is_exclusive(v_pred_753_);
if (v_isSharedCheck_914_ == 0)
{
v___x_868_ = v_pred_753_;
v_isShared_869_ = v_isSharedCheck_914_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_idx_866_);
lean_inc(v_expr_865_);
lean_inc(v_w_864_);
lean_dec(v_pred_753_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_914_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v_expr_871_; lean_object* v___x_876_; 
lean_inc(v_w_864_);
v___x_876_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_752_, v_w_864_, v_expr_865_, v_a_754_, v_a_755_);
switch(lean_obj_tag(v___x_876_))
{
case 0:
{
lean_object* v_idx_877_; lean_object* v___x_878_; 
v_idx_877_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_idx_877_);
lean_dec_ref_known(v___x_876_, 2);
lean_inc(v_w_864_);
v___x_878_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v_w_864_, v_idx_877_);
v_expr_871_ = v___x_878_;
goto v___jp_870_;
}
case 1:
{
lean_object* v_val_879_; uint8_t v___x_880_; lean_object* v___x_881_; 
lean_del_object(v___x_868_);
lean_dec(v_w_864_);
v_val_879_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_val_879_);
lean_dec_ref_known(v___x_876_, 2);
v___x_880_ = l_Nat_testBit(v_val_879_, v_idx_866_);
lean_dec(v_idx_866_);
lean_dec(v_val_879_);
v___x_881_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_880_);
return v___x_881_;
}
case 2:
{
lean_object* v_w_882_; lean_object* v_start_883_; lean_object* v_expr_884_; lean_object* v___x_885_; 
v_w_882_ = lean_ctor_get(v___x_876_, 0);
lean_inc(v_w_882_);
v_start_883_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_start_883_);
v_expr_884_ = lean_ctor_get(v___x_876_, 3);
lean_inc_ref(v_expr_884_);
lean_dec_ref_known(v___x_876_, 4);
lean_inc(v_w_864_);
v___x_885_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_882_, v_start_883_, v_w_864_, v_expr_884_);
v_expr_871_ = v___x_885_;
goto v___jp_870_;
}
case 3:
{
lean_object* v_lhs_886_; uint8_t v_op_887_; lean_object* v_rhs_888_; lean_object* v___x_889_; 
v_lhs_886_ = lean_ctor_get(v___x_876_, 1);
lean_inc_ref(v_lhs_886_);
v_op_887_ = lean_ctor_get_uint8(v___x_876_, sizeof(void*)*3 + 8);
v_rhs_888_ = lean_ctor_get(v___x_876_, 2);
lean_inc_ref(v_rhs_888_);
lean_dec_ref_known(v___x_876_, 3);
lean_inc(v_w_864_);
v___x_889_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_864_, v_lhs_886_, v_op_887_, v_rhs_888_);
v_expr_871_ = v___x_889_;
goto v___jp_870_;
}
case 4:
{
lean_object* v_op_890_; lean_object* v_operand_891_; lean_object* v___x_892_; 
v_op_890_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_op_890_);
v_operand_891_ = lean_ctor_get(v___x_876_, 2);
lean_inc_ref(v_operand_891_);
lean_dec_ref_known(v___x_876_, 3);
lean_inc(v_w_864_);
v___x_892_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v_w_864_, v_op_890_, v_operand_891_);
v_expr_871_ = v___x_892_;
goto v___jp_870_;
}
case 5:
{
lean_object* v_l_893_; lean_object* v_r_894_; lean_object* v_lhs_895_; lean_object* v_rhs_896_; lean_object* v___x_897_; 
v_l_893_ = lean_ctor_get(v___x_876_, 0);
lean_inc(v_l_893_);
v_r_894_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_r_894_);
v_lhs_895_ = lean_ctor_get(v___x_876_, 3);
lean_inc_ref(v_lhs_895_);
v_rhs_896_ = lean_ctor_get(v___x_876_, 4);
lean_inc_ref(v_rhs_896_);
lean_dec_ref_known(v___x_876_, 5);
lean_inc(v_w_864_);
v___x_897_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_893_, v_r_894_, v_w_864_, v_lhs_895_, v_rhs_896_);
v_expr_871_ = v___x_897_;
goto v___jp_870_;
}
case 6:
{
lean_object* v_w_898_; lean_object* v_n_899_; lean_object* v_expr_900_; lean_object* v___x_901_; 
v_w_898_ = lean_ctor_get(v___x_876_, 0);
lean_inc(v_w_898_);
v_n_899_ = lean_ctor_get(v___x_876_, 2);
lean_inc(v_n_899_);
v_expr_900_ = lean_ctor_get(v___x_876_, 3);
lean_inc_ref(v_expr_900_);
lean_dec_ref_known(v___x_876_, 4);
lean_inc(v_w_864_);
v___x_901_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_898_, v_w_864_, v_n_899_, v_expr_900_);
v_expr_871_ = v___x_901_;
goto v___jp_870_;
}
case 7:
{
lean_object* v_n_902_; lean_object* v_lhs_903_; lean_object* v_rhs_904_; lean_object* v___x_905_; 
v_n_902_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_n_902_);
v_lhs_903_ = lean_ctor_get(v___x_876_, 2);
lean_inc_ref(v_lhs_903_);
v_rhs_904_ = lean_ctor_get(v___x_876_, 3);
lean_inc_ref(v_rhs_904_);
lean_dec_ref_known(v___x_876_, 4);
lean_inc(v_w_864_);
v___x_905_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v_w_864_, v_n_902_, v_lhs_903_, v_rhs_904_);
v_expr_871_ = v___x_905_;
goto v___jp_870_;
}
case 8:
{
lean_object* v_n_906_; lean_object* v_lhs_907_; lean_object* v_rhs_908_; lean_object* v___x_909_; 
v_n_906_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_n_906_);
v_lhs_907_ = lean_ctor_get(v___x_876_, 2);
lean_inc_ref(v_lhs_907_);
v_rhs_908_ = lean_ctor_get(v___x_876_, 3);
lean_inc_ref(v_rhs_908_);
lean_dec_ref_known(v___x_876_, 4);
lean_inc(v_w_864_);
v___x_909_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v_w_864_, v_n_906_, v_lhs_907_, v_rhs_908_);
v_expr_871_ = v___x_909_;
goto v___jp_870_;
}
default: 
{
lean_object* v_n_910_; lean_object* v_lhs_911_; lean_object* v_rhs_912_; lean_object* v___x_913_; 
v_n_910_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_n_910_);
v_lhs_911_ = lean_ctor_get(v___x_876_, 2);
lean_inc_ref(v_lhs_911_);
v_rhs_912_ = lean_ctor_get(v___x_876_, 3);
lean_inc_ref(v_rhs_912_);
lean_dec_ref_known(v___x_876_, 4);
lean_inc(v_w_864_);
v___x_913_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v_w_864_, v_n_910_, v_lhs_911_, v_rhs_912_);
v_expr_871_ = v___x_913_;
goto v___jp_870_;
}
}
v___jp_870_:
{
lean_object* v___x_873_; 
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 1, v_expr_871_);
v___x_873_ = v___x_868_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_w_864_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_expr_871_);
lean_ctor_set(v_reuseFailAlloc_875_, 2, v_idx_866_);
v___x_873_ = v_reuseFailAlloc_875_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_874_; 
v___x_874_ = l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(v___x_873_);
return v___x_874_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg___boxed(lean_object* v_inst_915_, lean_object* v_pred_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_915_, v_pred_916_, v_a_917_, v_a_918_);
lean_dec(v_a_918_);
lean_dec(v_a_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM(lean_object* v_00_u03b1_921_, lean_object* v_inst_922_, lean_object* v_00_u03c3_923_, lean_object* v_pred_924_, lean_object* v_a_925_, lean_object* v_a_926_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_922_, v_pred_924_, v_a_925_, v_a_926_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___boxed(lean_object* v_00_u03b1_929_, lean_object* v_inst_930_, lean_object* v_00_u03c3_931_, lean_object* v_pred_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM(v_00_u03b1_929_, v_inst_930_, v_00_u03c3_931_, v_pred_932_, v_a_933_, v_a_934_);
lean_dec(v_a_934_);
lean_dec(v_a_933_);
return v_res_936_;
}
}
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0(void){
_start:
{
uint8_t v___x_937_; lean_object* v___x_938_; 
v___x_937_ = 1;
v___x_938_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_937_);
return v___x_938_;
}
}
static lean_object* _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1(void){
_start:
{
uint8_t v___x_939_; lean_object* v___x_940_; 
v___x_939_ = 0;
v___x_940_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(lean_object* v_x_941_){
_start:
{
switch(lean_obj_tag(v_x_941_))
{
case 1:
{
uint8_t v_a_942_; 
v_a_942_ = lean_ctor_get_uint8(v_x_941_, 8);
lean_dec_ref_known(v_x_941_, 0);
if (v_a_942_ == 0)
{
lean_object* v___x_943_; 
v___x_943_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0);
return v___x_943_;
}
else
{
lean_object* v___x_944_; 
v___x_944_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1);
return v___x_944_;
}
}
case 2:
{
lean_object* v_a_945_; 
v_a_945_ = lean_ctor_get(v_x_941_, 0);
lean_inc_ref(v_a_945_);
lean_dec_ref_known(v_x_941_, 1);
return v_a_945_;
}
default: 
{
lean_object* v___x_946_; 
v___x_946_ = l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(v_x_941_);
return v___x_946_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkGate(uint8_t v_g_947_, lean_object* v_x_948_, lean_object* v_y_949_){
_start:
{
if (lean_obj_tag(v_x_948_) == 1)
{
if (lean_obj_tag(v_y_949_) == 1)
{
uint8_t v_a_954_; uint8_t v_a_955_; uint8_t v___x_956_; lean_object* v___x_957_; 
v_a_954_ = lean_ctor_get_uint8(v_x_948_, 8);
lean_dec_ref_known(v_x_948_, 0);
v_a_955_ = lean_ctor_get_uint8(v_y_949_, 8);
lean_dec_ref_known(v_y_949_, 0);
v___x_956_ = l_Std_Tactic_BVDecide_Gate_eval(v_g_947_, v_a_954_, v_a_955_);
v___x_957_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_956_);
return v___x_957_;
}
else
{
uint8_t v_a_958_; 
v_a_958_ = lean_ctor_get_uint8(v_x_948_, 8);
lean_dec_ref_known(v_x_948_, 0);
if (v_a_958_ == 0)
{
switch(v_g_947_)
{
case 0:
{
lean_dec_ref(v_y_949_);
goto v___jp_950_;
}
case 2:
{
lean_object* v___x_959_; 
v___x_959_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(v_y_949_);
return v___x_959_;
}
default: 
{
return v_y_949_;
}
}
}
else
{
switch(v_g_947_)
{
case 1:
{
lean_object* v___x_960_; 
v___x_960_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(v_y_949_);
return v___x_960_;
}
case 3:
{
lean_dec_ref(v_y_949_);
goto v___jp_952_;
}
default: 
{
return v_y_949_;
}
}
}
}
}
else
{
switch(v_g_947_)
{
case 0:
{
if (lean_obj_tag(v_y_949_) == 1)
{
uint8_t v_a_961_; 
v_a_961_ = lean_ctor_get_uint8(v_y_949_, 8);
lean_dec_ref_known(v_y_949_, 0);
if (v_a_961_ == 0)
{
lean_dec_ref(v_x_948_);
goto v___jp_950_;
}
else
{
return v_x_948_;
}
}
else
{
lean_object* v___x_962_; 
v___x_962_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v_g_947_, v_x_948_, v_y_949_);
return v___x_962_;
}
}
case 1:
{
if (lean_obj_tag(v_y_949_) == 1)
{
uint8_t v_a_963_; 
v_a_963_ = lean_ctor_get_uint8(v_y_949_, 8);
lean_dec_ref_known(v_y_949_, 0);
if (v_a_963_ == 0)
{
return v_x_948_;
}
else
{
lean_object* v___x_964_; 
v___x_964_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(v_x_948_);
return v___x_964_;
}
}
else
{
lean_object* v___x_965_; 
v___x_965_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v_g_947_, v_x_948_, v_y_949_);
return v___x_965_;
}
}
case 2:
{
if (lean_obj_tag(v_y_949_) == 1)
{
uint8_t v_a_966_; 
v_a_966_ = lean_ctor_get_uint8(v_y_949_, 8);
lean_dec_ref_known(v_y_949_, 0);
if (v_a_966_ == 0)
{
lean_object* v___x_967_; 
v___x_967_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(v_x_948_);
return v___x_967_;
}
else
{
return v_x_948_;
}
}
else
{
lean_object* v___x_968_; 
v___x_968_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v_g_947_, v_x_948_, v_y_949_);
return v___x_968_;
}
}
default: 
{
if (lean_obj_tag(v_y_949_) == 1)
{
uint8_t v_a_969_; 
v_a_969_ = lean_ctor_get_uint8(v_y_949_, 8);
lean_dec_ref_known(v_y_949_, 0);
if (v_a_969_ == 0)
{
return v_x_948_;
}
else
{
lean_dec_ref(v_x_948_);
goto v___jp_952_;
}
}
else
{
lean_object* v___x_970_; 
v___x_970_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v_g_947_, v_x_948_, v_y_949_);
return v___x_970_;
}
}
}
}
v___jp_950_:
{
lean_object* v___x_951_; 
v___x_951_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__1);
return v___x_951_;
}
v___jp_952_:
{
lean_object* v___x_953_; 
v___x_953_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot___closed__0);
return v___x_953_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkGate___boxed(lean_object* v_g_971_, lean_object* v_x_972_, lean_object* v_y_973_){
_start:
{
uint8_t v_g_boxed_974_; lean_object* v_res_975_; 
v_g_boxed_974_ = lean_unbox(v_g_971_);
v_res_975_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkGate(v_g_boxed_974_, v_x_972_, v_y_973_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg(lean_object* v_inst_980_, lean_object* v_expr_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
switch(lean_obj_tag(v_expr_981_))
{
case 0:
{
lean_object* v_a_985_; 
v_a_985_ = lean_ctor_get(v_expr_981_, 0);
lean_inc_ref(v_a_985_);
lean_dec_ref_known(v_expr_981_, 1);
if (lean_obj_tag(v_a_985_) == 0)
{
lean_object* v___x_986_; 
v___x_986_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v_a_985_, v_a_982_, v_a_983_);
return v___x_986_;
}
else
{
lean_object* v_w_987_; lean_object* v_expr_988_; lean_object* v_idx_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v_w_987_ = lean_ctor_get(v_a_985_, 0);
v_expr_988_ = lean_ctor_get(v_a_985_, 1);
v_idx_989_ = lean_ctor_get(v_a_985_, 2);
v___x_990_ = lean_unsigned_to_nat(1u);
v___x_991_ = lean_nat_dec_eq(v_w_987_, v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; 
v___x_992_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v_a_985_, v_a_982_, v_a_983_);
return v___x_992_;
}
else
{
lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1083_; 
lean_inc(v_idx_989_);
lean_inc_ref(v_expr_988_);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_a_985_);
if (v_isSharedCheck_1083_ == 0)
{
lean_object* v_unused_1084_; lean_object* v_unused_1085_; lean_object* v_unused_1086_; 
v_unused_1084_ = lean_ctor_get(v_a_985_, 2);
lean_dec(v_unused_1084_);
v_unused_1085_ = lean_ctor_get(v_a_985_, 1);
lean_dec(v_unused_1085_);
v_unused_1086_ = lean_ctor_get(v_a_985_, 0);
lean_dec(v_unused_1086_);
v___x_994_ = v_a_985_;
v_isShared_995_ = v_isSharedCheck_1083_;
goto v_resetjp_993_;
}
else
{
lean_dec(v_a_985_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1083_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
switch(lean_obj_tag(v_expr_988_))
{
case 0:
{
lean_object* v_idx_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v_idx_996_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_idx_996_);
lean_dec_ref_known(v_expr_988_, 2);
v___x_997_ = lean_unsigned_to_nat(0u);
v___x_998_ = lean_nat_dec_eq(v_idx_989_, v___x_997_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; lean_object* v___x_1001_; 
v___x_999_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v___x_990_, v_idx_996_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_999_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1001_ = v___x_994_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v___x_999_);
lean_ctor_set(v_reuseFailAlloc_1003_, 2, v_idx_989_);
v___x_1001_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
lean_object* v___x_1002_; 
v___x_1002_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1001_, v_a_982_, v_a_983_);
return v___x_1002_;
}
}
else
{
lean_object* v_boolAtom_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; 
lean_dec(v_idx_989_);
v_boolAtom_1004_ = lean_ctor_get(v_inst_980_, 1);
lean_inc(v_idx_996_);
v___x_1005_ = l_Std_Tactic_BVDecide_BVExpr_var___override(v___x_990_, v_idx_996_);
lean_inc_ref(v_boolAtom_1004_);
lean_inc(v_a_982_);
v___x_1006_ = lean_apply_2(v_boolAtom_1004_, v_a_982_, v_idx_996_);
if (lean_obj_tag(v___x_1006_) == 0)
{
lean_object* v___x_1008_; 
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 2, v___x_997_);
lean_ctor_set(v___x_994_, 1, v___x_1005_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1008_ = v___x_994_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v___x_1005_);
lean_ctor_set(v_reuseFailAlloc_1010_, 2, v___x_997_);
v___x_1008_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1009_; 
v___x_1009_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1008_, v_a_982_, v_a_983_);
return v___x_1009_;
}
}
else
{
lean_object* v_val_1011_; lean_object* v___x_1012_; 
lean_dec_ref(v___x_1005_);
lean_del_object(v___x_994_);
v_val_1011_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_val_1011_);
lean_dec_ref_known(v___x_1006_, 1);
v___x_1012_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_val_1011_, v_a_982_, v_a_983_);
return v___x_1012_;
}
}
}
case 1:
{
lean_object* v_val_1013_; lean_object* v___x_1014_; lean_object* v___x_1016_; 
v_val_1013_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_val_1013_);
lean_dec_ref_known(v_expr_988_, 2);
v___x_1014_ = l_Std_Tactic_BVDecide_BVExpr_const___override(v___x_990_, v_val_1013_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1014_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1016_ = v___x_994_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1014_);
lean_ctor_set(v_reuseFailAlloc_1018_, 2, v_idx_989_);
v___x_1016_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
lean_object* v___x_1017_; 
v___x_1017_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1016_, v_a_982_, v_a_983_);
return v___x_1017_;
}
}
case 2:
{
lean_object* v_w_1019_; lean_object* v_start_1020_; lean_object* v_expr_1021_; lean_object* v___x_1022_; lean_object* v___x_1024_; 
v_w_1019_ = lean_ctor_get(v_expr_988_, 0);
lean_inc(v_w_1019_);
v_start_1020_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_start_1020_);
v_expr_1021_ = lean_ctor_get(v_expr_988_, 3);
lean_inc_ref(v_expr_1021_);
lean_dec_ref_known(v_expr_988_, 4);
v___x_1022_ = l_Std_Tactic_BVDecide_BVExpr_extract___override(v_w_1019_, v_start_1020_, v___x_990_, v_expr_1021_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1022_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1024_ = v___x_994_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v___x_1022_);
lean_ctor_set(v_reuseFailAlloc_1026_, 2, v_idx_989_);
v___x_1024_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1025_; 
v___x_1025_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1024_, v_a_982_, v_a_983_);
return v___x_1025_;
}
}
case 3:
{
lean_object* v_lhs_1027_; uint8_t v_op_1028_; lean_object* v_rhs_1029_; lean_object* v___x_1030_; lean_object* v___x_1032_; 
v_lhs_1027_ = lean_ctor_get(v_expr_988_, 1);
lean_inc_ref(v_lhs_1027_);
v_op_1028_ = lean_ctor_get_uint8(v_expr_988_, sizeof(void*)*3 + 8);
v_rhs_1029_ = lean_ctor_get(v_expr_988_, 2);
lean_inc_ref(v_rhs_1029_);
lean_dec_ref_known(v_expr_988_, 3);
v___x_1030_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v___x_990_, v_lhs_1027_, v_op_1028_, v_rhs_1029_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1030_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1032_ = v___x_994_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1034_, 1, v___x_1030_);
lean_ctor_set(v_reuseFailAlloc_1034_, 2, v_idx_989_);
v___x_1032_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1033_; 
v___x_1033_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1032_, v_a_982_, v_a_983_);
return v___x_1033_;
}
}
case 4:
{
lean_object* v_op_1035_; lean_object* v_operand_1036_; lean_object* v___x_1037_; lean_object* v___x_1039_; 
v_op_1035_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_op_1035_);
v_operand_1036_ = lean_ctor_get(v_expr_988_, 2);
lean_inc_ref(v_operand_1036_);
lean_dec_ref_known(v_expr_988_, 3);
v___x_1037_ = l_Std_Tactic_BVDecide_BVExpr_un___override(v___x_990_, v_op_1035_, v_operand_1036_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1037_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1039_ = v___x_994_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1041_, 1, v___x_1037_);
lean_ctor_set(v_reuseFailAlloc_1041_, 2, v_idx_989_);
v___x_1039_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
lean_object* v___x_1040_; 
v___x_1040_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1039_, v_a_982_, v_a_983_);
return v___x_1040_;
}
}
case 5:
{
lean_object* v_l_1042_; lean_object* v_r_1043_; lean_object* v_lhs_1044_; lean_object* v_rhs_1045_; lean_object* v___x_1046_; lean_object* v___x_1048_; 
v_l_1042_ = lean_ctor_get(v_expr_988_, 0);
lean_inc(v_l_1042_);
v_r_1043_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_r_1043_);
v_lhs_1044_ = lean_ctor_get(v_expr_988_, 3);
lean_inc_ref(v_lhs_1044_);
v_rhs_1045_ = lean_ctor_get(v_expr_988_, 4);
lean_inc_ref(v_rhs_1045_);
lean_dec_ref_known(v_expr_988_, 5);
v___x_1046_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_1042_, v_r_1043_, v___x_990_, v_lhs_1044_, v_rhs_1045_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1046_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1048_ = v___x_994_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1050_, 2, v_idx_989_);
v___x_1048_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; 
v___x_1049_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1048_, v_a_982_, v_a_983_);
return v___x_1049_;
}
}
case 6:
{
lean_object* v_w_1051_; lean_object* v_n_1052_; lean_object* v_expr_1053_; lean_object* v___x_1054_; lean_object* v___x_1056_; 
v_w_1051_ = lean_ctor_get(v_expr_988_, 0);
lean_inc(v_w_1051_);
v_n_1052_ = lean_ctor_get(v_expr_988_, 2);
lean_inc(v_n_1052_);
v_expr_1053_ = lean_ctor_get(v_expr_988_, 3);
lean_inc_ref(v_expr_1053_);
lean_dec_ref_known(v_expr_988_, 4);
v___x_1054_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_1051_, v___x_990_, v_n_1052_, v_expr_1053_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1054_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1056_ = v___x_994_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1058_, 2, v_idx_989_);
v___x_1056_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1057_; 
v___x_1057_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1056_, v_a_982_, v_a_983_);
return v___x_1057_;
}
}
case 7:
{
lean_object* v_n_1059_; lean_object* v_lhs_1060_; lean_object* v_rhs_1061_; lean_object* v___x_1062_; lean_object* v___x_1064_; 
v_n_1059_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_n_1059_);
v_lhs_1060_ = lean_ctor_get(v_expr_988_, 2);
lean_inc_ref(v_lhs_1060_);
v_rhs_1061_ = lean_ctor_get(v_expr_988_, 3);
lean_inc_ref(v_rhs_1061_);
lean_dec_ref_known(v_expr_988_, 4);
v___x_1062_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(v___x_990_, v_n_1059_, v_lhs_1060_, v_rhs_1061_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1062_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1064_ = v___x_994_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1066_, 1, v___x_1062_);
lean_ctor_set(v_reuseFailAlloc_1066_, 2, v_idx_989_);
v___x_1064_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1065_; 
v___x_1065_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1064_, v_a_982_, v_a_983_);
return v___x_1065_;
}
}
case 8:
{
lean_object* v_n_1067_; lean_object* v_lhs_1068_; lean_object* v_rhs_1069_; lean_object* v___x_1070_; lean_object* v___x_1072_; 
v_n_1067_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_n_1067_);
v_lhs_1068_ = lean_ctor_get(v_expr_988_, 2);
lean_inc_ref(v_lhs_1068_);
v_rhs_1069_ = lean_ctor_get(v_expr_988_, 3);
lean_inc_ref(v_rhs_1069_);
lean_dec_ref_known(v_expr_988_, 4);
v___x_1070_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(v___x_990_, v_n_1067_, v_lhs_1068_, v_rhs_1069_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1070_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1072_ = v___x_994_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v___x_1070_);
lean_ctor_set(v_reuseFailAlloc_1074_, 2, v_idx_989_);
v___x_1072_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
lean_object* v___x_1073_; 
v___x_1073_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1072_, v_a_982_, v_a_983_);
return v___x_1073_;
}
}
default: 
{
lean_object* v_n_1075_; lean_object* v_lhs_1076_; lean_object* v_rhs_1077_; lean_object* v___x_1078_; lean_object* v___x_1080_; 
v_n_1075_ = lean_ctor_get(v_expr_988_, 1);
lean_inc(v_n_1075_);
v_lhs_1076_ = lean_ctor_get(v_expr_988_, 2);
lean_inc_ref(v_lhs_1076_);
v_rhs_1077_ = lean_ctor_get(v_expr_988_, 3);
lean_inc_ref(v_rhs_1077_);
lean_dec_ref_known(v_expr_988_, 4);
v___x_1078_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(v___x_990_, v_n_1075_, v_lhs_1076_, v_rhs_1077_);
if (v_isShared_995_ == 0)
{
lean_ctor_set(v___x_994_, 1, v___x_1078_);
lean_ctor_set(v___x_994_, 0, v___x_990_);
v___x_1080_ = v___x_994_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v___x_1078_);
lean_ctor_set(v_reuseFailAlloc_1082_, 2, v_idx_989_);
v___x_1080_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1081_; 
v___x_1081_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVPred_substM___redArg(v_inst_980_, v___x_1080_, v_a_982_, v_a_983_);
return v___x_1081_;
}
}
}
}
}
}
}
case 1:
{
lean_dec_ref(v_inst_980_);
return v_expr_981_;
}
case 2:
{
lean_object* v_a_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v_a_1087_ = lean_ctor_get(v_expr_981_, 0);
lean_inc_ref(v_a_1087_);
lean_dec_ref_known(v_expr_981_, 1);
v___x_1088_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1087_, v_a_982_, v_a_983_);
v___x_1089_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkNot(v___x_1088_);
return v___x_1089_;
}
case 3:
{
uint8_t v_a_1090_; lean_object* v_a_1091_; lean_object* v_a_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v_a_1090_ = lean_ctor_get_uint8(v_expr_981_, sizeof(void*)*2 + 8);
v_a_1091_ = lean_ctor_get(v_expr_981_, 0);
lean_inc_ref(v_a_1091_);
v_a_1092_ = lean_ctor_get(v_expr_981_, 1);
lean_inc_ref(v_a_1092_);
lean_dec_ref_known(v_expr_981_, 2);
lean_inc_ref(v_inst_980_);
v___x_1093_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1091_, v_a_982_, v_a_983_);
v___x_1094_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1092_, v_a_982_, v_a_983_);
v___x_1095_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_mkGate(v_a_1090_, v___x_1093_, v___x_1094_);
return v___x_1095_;
}
default: 
{
lean_object* v_a_1096_; lean_object* v_a_1097_; lean_object* v_a_1098_; lean_object* v___x_1099_; 
v_a_1096_ = lean_ctor_get(v_expr_981_, 0);
lean_inc_ref(v_a_1096_);
v_a_1097_ = lean_ctor_get(v_expr_981_, 1);
lean_inc_ref(v_a_1097_);
v_a_1098_ = lean_ctor_get(v_expr_981_, 2);
lean_inc_ref(v_a_1098_);
lean_dec_ref_known(v_expr_981_, 3);
lean_inc_ref(v_inst_980_);
v___x_1099_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1096_, v_a_982_, v_a_983_);
if (lean_obj_tag(v___x_1099_) == 1)
{
uint8_t v_a_1100_; 
v_a_1100_ = lean_ctor_get_uint8(v___x_1099_, 8);
lean_dec_ref_known(v___x_1099_, 0);
if (v_a_1100_ == 0)
{
lean_object* v___x_1101_; 
lean_dec_ref(v_a_1097_);
v___x_1101_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1098_, v_a_982_, v_a_983_);
return v___x_1101_;
}
else
{
lean_object* v___x_1102_; 
lean_dec_ref(v_a_1098_);
v___x_1102_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1097_, v_a_982_, v_a_983_);
return v___x_1102_;
}
}
else
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
lean_inc_ref(v_inst_980_);
v___x_1103_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1097_, v_a_982_, v_a_983_);
v___x_1104_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_980_, v_a_1098_, v_a_982_, v_a_983_);
v___x_1105_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(v___x_1099_, v___x_1103_, v___x_1104_);
return v___x_1105_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(lean_object* v_inst_1106_, lean_object* v_expr_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_){
_start:
{
lean_object* v___f_1111_; lean_object* v___x_1112_; lean_object* v_logicalMap_1113_; lean_object* v___f_1114_; lean_object* v___x_1115_; 
v___f_1111_ = ((lean_object*)(l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__0));
v___x_1112_ = lean_st_ref_get(v_a_1109_);
v_logicalMap_1113_ = lean_ctor_get(v___x_1112_, 1);
lean_inc_ref(v_logicalMap_1113_);
lean_dec(v___x_1112_);
v___f_1114_ = ((lean_object*)(l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___closed__2));
lean_inc_ref(v_expr_1107_);
v___x_1115_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_1114_, v___f_1111_, v_logicalMap_1113_, v_expr_1107_);
lean_dec_ref(v_logicalMap_1113_);
if (lean_obj_tag(v___x_1115_) == 0)
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v_exprMap_1118_; lean_object* v_logicalMap_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1128_; 
lean_inc_ref(v_expr_1107_);
v___x_1116_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg(v_inst_1106_, v_expr_1107_, v_a_1108_, v_a_1109_);
v___x_1117_ = lean_st_ref_take(v_a_1109_);
v_exprMap_1118_ = lean_ctor_get(v___x_1117_, 0);
v_logicalMap_1119_ = lean_ctor_get(v___x_1117_, 1);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1121_ = v___x_1117_;
v_isShared_1122_ = v_isSharedCheck_1128_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_logicalMap_1119_);
lean_inc(v_exprMap_1118_);
lean_dec(v___x_1117_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1128_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1123_; lean_object* v___x_1125_; 
lean_inc_ref(v___x_1116_);
v___x_1123_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_1114_, v___f_1111_, v_logicalMap_1119_, v_expr_1107_, v___x_1116_);
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 1, v___x_1123_);
v___x_1125_ = v___x_1121_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_exprMap_1118_);
lean_ctor_set(v_reuseFailAlloc_1127_, 1, v___x_1123_);
v___x_1125_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v___x_1126_; 
v___x_1126_ = lean_st_ref_put(v_a_1109_, v___x_1125_);
return v___x_1116_;
}
}
}
else
{
lean_object* v_val_1129_; 
lean_dec_ref(v_expr_1107_);
lean_dec_ref(v_inst_1106_);
v_val_1129_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_val_1129_);
lean_dec_ref_known(v___x_1115_, 1);
return v_val_1129_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg___boxed(lean_object* v_inst_1130_, lean_object* v_expr_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_1130_, v_expr_1131_, v_a_1132_, v_a_1133_);
lean_dec(v_a_1133_);
lean_dec(v_a_1132_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg___boxed(lean_object* v_inst_1136_, lean_object* v_expr_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg(v_inst_1136_, v_expr_1137_, v_a_1138_, v_a_1139_);
lean_dec(v_a_1139_);
lean_dec(v_a_1138_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go(lean_object* v_00_u03b1_1142_, lean_object* v_inst_1143_, lean_object* v_00_u03c3_1144_, lean_object* v_expr_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___redArg(v_inst_1143_, v_expr_1145_, v_a_1146_, v_a_1147_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go___boxed(lean_object* v_00_u03b1_1150_, lean_object* v_inst_1151_, lean_object* v_00_u03c3_1152_, lean_object* v_expr_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM_go(v_00_u03b1_1150_, v_inst_1151_, v_00_u03c3_1152_, v_expr_1153_, v_a_1154_, v_a_1155_);
lean_dec(v_a_1155_);
lean_dec(v_a_1154_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM(lean_object* v_00_u03b1_1158_, lean_object* v_inst_1159_, lean_object* v_00_u03c3_1160_, lean_object* v_expr_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_1159_, v_expr_1161_, v_a_1162_, v_a_1163_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___boxed(lean_object* v_00_u03b1_1166_, lean_object* v_inst_1167_, lean_object* v_00_u03c3_1168_, lean_object* v_expr_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM(v_00_u03b1_1166_, v_inst_1167_, v_00_u03c3_1168_, v_expr_1169_, v_a_1170_, v_a_1171_);
lean_dec(v_a_1171_);
lean_dec(v_a_1170_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute___redArg___lam__0(lean_object* v_inst_1174_, lean_object* v_w_1175_, lean_object* v_expr_1176_, lean_object* v_subst_1177_, lean_object* v_00_u03c3_1178_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1180_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2);
v___x_1181_ = lean_st_mk_ref(v___x_1180_);
v___x_1182_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVExpr_substM___redArg(v_inst_1174_, v_w_1175_, v_expr_1176_, v_subst_1177_, v___x_1181_);
v___x_1183_ = lean_st_ref_get(v___x_1181_);
lean_dec(v___x_1181_);
lean_dec(v___x_1183_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute___redArg___lam__0___boxed(lean_object* v_inst_1184_, lean_object* v_w_1185_, lean_object* v_expr_1186_, lean_object* v_subst_1187_, lean_object* v_00_u03c3_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_Std_Tactic_BVDecide_BVExpr_substitute___redArg___lam__0(v_inst_1184_, v_w_1185_, v_expr_1186_, v_subst_1187_, v_00_u03c3_1188_);
lean_dec(v_subst_1187_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute___redArg(lean_object* v_w_1191_, lean_object* v_inst_1192_, lean_object* v_subst_1193_, lean_object* v_expr_1194_){
_start:
{
lean_object* v___f_1195_; lean_object* v___x_1196_; 
v___f_1195_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_BVExpr_substitute___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1195_, 0, v_inst_1192_);
lean_closure_set(v___f_1195_, 1, v_w_1191_);
lean_closure_set(v___f_1195_, 2, v_expr_1194_);
lean_closure_set(v___f_1195_, 3, v_subst_1193_);
v___x_1196_ = l_runST___redArg(v___f_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_substitute(lean_object* v_00_u03b1_1197_, lean_object* v_w_1198_, lean_object* v_inst_1199_, lean_object* v_subst_1200_, lean_object* v_expr_1201_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Std_Tactic_BVDecide_BVExpr_substitute___redArg(v_w_1198_, v_inst_1199_, v_subst_1200_, v_expr_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg___lam__0(lean_object* v_inst_1203_, lean_object* v_expr_1204_, lean_object* v_subst_1205_, lean_object* v_00_u03c3_1206_){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1208_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2);
v___x_1209_ = lean_st_mk_ref(v___x_1208_);
v___x_1210_ = l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___redArg(v_inst_1203_, v_expr_1204_, v_subst_1205_, v___x_1209_);
v___x_1211_ = lean_st_ref_get(v___x_1209_);
lean_dec(v___x_1209_);
lean_dec(v___x_1211_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg___lam__0___boxed(lean_object* v_inst_1212_, lean_object* v_expr_1213_, lean_object* v_subst_1214_, lean_object* v_00_u03c3_1215_, lean_object* v___y_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg___lam__0(v_inst_1212_, v_expr_1213_, v_subst_1214_, v_00_u03c3_1215_);
lean_dec(v_subst_1214_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg(lean_object* v_inst_1218_, lean_object* v_subst_1219_, lean_object* v_expr_1220_){
_start:
{
lean_object* v___f_1221_; lean_object* v___x_1222_; 
v___f_1221_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_1221_, 0, v_inst_1218_);
lean_closure_set(v___f_1221_, 1, v_expr_1220_);
lean_closure_set(v___f_1221_, 2, v_subst_1219_);
v___x_1222_ = l_runST___redArg(v___f_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substitute(lean_object* v_00_u03b1_1223_, lean_object* v_inst_1224_, lean_object* v_subst_1225_, lean_object* v_expr_1226_){
_start:
{
lean_object* v___x_1227_; 
v___x_1227_ = l_Std_Tactic_BVDecide_BVLogicalExpr_substitute___redArg(v_inst_1224_, v_subst_1225_, v_expr_1226_);
return v___x_1227_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1228_; 
v___x_1228_ = l_instMonadST___redArg();
return v___x_1228_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___x_1229_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__0, &l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__0_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__0);
v___x_1230_ = l_StateRefT_x27_instMonad___redArg(v___x_1229_);
return v___x_1230_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1231_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__1, &l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__1_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__1);
v___x_1232_ = l_ReaderT_instMonad___redArg(v___x_1231_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0(lean_object* v_inst_1233_, lean_object* v_exprs_1234_, lean_object* v_subst_1235_, lean_object* v_00_u03c3_1236_){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; size_t v_sz_1242_; size_t v___x_1243_; lean_object* v___x_82__overap_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1238_ = lean_obj_once(&l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2, &l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2_once, _init_l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_SubstM_run___redArg___lam__0___closed__2);
v___x_1239_ = lean_st_mk_ref(v___x_1238_);
v___x_1240_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__2, &l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__2_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___closed__2);
v___x_1241_ = lean_alloc_closure((void*)(l___private_Std_Tactic_BVDecide_Bitblast_Substitute_0__Std_Tactic_BVDecide_Substitute_BVLogicalExpr_substM___boxed), 7, 3);
lean_closure_set(v___x_1241_, 0, lean_box(0));
lean_closure_set(v___x_1241_, 1, v_inst_1233_);
lean_closure_set(v___x_1241_, 2, lean_box(0));
v_sz_1242_ = lean_array_size(v_exprs_1234_);
v___x_1243_ = ((size_t)0ULL);
v___x_82__overap_1244_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1240_, v___x_1241_, v_sz_1242_, v___x_1243_, v_exprs_1234_);
lean_inc(v___x_1239_);
v___x_1245_ = lean_apply_3(v___x_82__overap_1244_, v_subst_1235_, v___x_1239_, lean_box(0));
v___x_1246_ = lean_st_ref_get(v___x_1239_);
lean_dec(v___x_1239_);
lean_dec(v___x_1246_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___boxed(lean_object* v_inst_1247_, lean_object* v_exprs_1248_, lean_object* v_subst_1249_, lean_object* v_00_u03c3_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v_res_1252_; 
v_res_1252_ = l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0(v_inst_1247_, v_exprs_1248_, v_subst_1249_, v_00_u03c3_1250_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg(lean_object* v_inst_1253_, lean_object* v_subst_1254_, lean_object* v_exprs_1255_){
_start:
{
lean_object* v___f_1256_; lean_object* v___x_1257_; 
v___f_1256_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_1256_, 0, v_inst_1253_);
lean_closure_set(v___f_1256_, 1, v_exprs_1255_);
lean_closure_set(v___f_1256_, 2, v_subst_1254_);
v___x_1257_ = l_runST___redArg(v___f_1256_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll(lean_object* v_00_u03b1_1258_, lean_object* v_inst_1259_, lean_object* v_subst_1260_, lean_object* v_exprs_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l_Std_Tactic_BVDecide_BVLogicalExpr_substituteAll___redArg(v_inst_1259_, v_subst_1260_, v_exprs_1261_);
return v___x_1262_;
}
}
lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_System_ST(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_Substitute(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_ST(builtin);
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
LEAN_EXPORT lean_object* meta_initialize_Std_Tactic_BVDecide_Bitblast_Substitute(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin);
lean_object* initialize_Init_System_ST(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Tactic_BVDecide_Bitblast_Substitute(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_ST(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Circuit_Impl_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_Substitute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Tactic_BVDecide_Bitblast_Substitute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Tactic_BVDecide_Bitblast_Substitute(builtin);
}
#ifdef __cplusplus
}
#endif
