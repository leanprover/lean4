// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.CommRing.Types
// Imports: public import Init.Grind.Ring.CommSemiringAdapter public import Lean.Meta.Tactic.Grind.Types public import Lean.Meta.Sym.Arith.Types import Lean.Meta.Sym.Arith.Poly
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_rightpad___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_registerSolverExtension___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_SolverExtension_getState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_Grind_CommRing_instInhabitedExpr_default;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Grind_CommRing_instInhabitedPoly_default;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Grind_CommRing_Poly_degree(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_core_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_core_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_coreS_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_coreS_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_superpose_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_superpose_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_simp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_simp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_mul_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_mul_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_div_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_div_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_gcd_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_gcd_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_numEq0_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_numEq0_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_input_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_input_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_step_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_step_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_normEq0_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_normEq0_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_p(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_p___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState;
static const lean_array_object l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_ringExt;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_State_getRing___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getRing___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getRing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getRing___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyRing(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyRing___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getSemiring(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getSemiring___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifySemiring(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifySemiring___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCRing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCRing___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCRing(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCRing___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCSemiring(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCSemiring___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_ptr_tag(v_t_5_))
{
case 0:
{
lean_object* v_a_7_; lean_object* v_b_8_; lean_object* v_ra_9_; lean_object* v_rb_10_; lean_object* v___x_11_; 
v_a_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_7_);
v_b_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_b_8_);
v_ra_9_ = lean_ctor_get(v_t_5_, 2);
lean_inc_ref(v_ra_9_);
v_rb_10_ = lean_ctor_get(v_t_5_, 3);
lean_inc_ref(v_rb_10_);
lean_dec_ref_known(v_t_5_, 4);
v___x_11_ = lean_apply_4(v_k_6_, v_a_7_, v_b_8_, v_ra_9_, v_rb_10_);
return v___x_11_;
}
case 1:
{
lean_object* v_a_12_; lean_object* v_b_13_; lean_object* v_sa_14_; lean_object* v_sb_15_; lean_object* v_ra_16_; lean_object* v_rb_17_; lean_object* v___x_18_; 
v_a_12_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_12_);
v_b_13_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_b_13_);
v_sa_14_ = lean_ctor_get(v_t_5_, 2);
lean_inc_ref(v_sa_14_);
v_sb_15_ = lean_ctor_get(v_t_5_, 3);
lean_inc_ref(v_sb_15_);
v_ra_16_ = lean_ctor_get(v_t_5_, 4);
lean_inc_ref(v_ra_16_);
v_rb_17_ = lean_ctor_get(v_t_5_, 5);
lean_inc_ref(v_rb_17_);
lean_dec_ref_known(v_t_5_, 6);
v___x_18_ = lean_apply_6(v_k_6_, v_a_12_, v_b_13_, v_sa_14_, v_sb_15_, v_ra_16_, v_rb_17_);
return v___x_18_;
}
case 2:
{
lean_object* v_k_u2081_19_; lean_object* v_m_u2081_20_; lean_object* v_c_u2081_21_; lean_object* v_k_u2082_22_; lean_object* v_m_u2082_23_; lean_object* v_c_u2082_24_; lean_object* v___x_25_; 
v_k_u2081_19_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_k_u2081_19_);
v_m_u2081_20_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_m_u2081_20_);
v_c_u2081_21_ = lean_ctor_get(v_t_5_, 2);
lean_inc_ref(v_c_u2081_21_);
v_k_u2082_22_ = lean_ctor_get(v_t_5_, 3);
lean_inc(v_k_u2082_22_);
v_m_u2082_23_ = lean_ctor_get(v_t_5_, 4);
lean_inc(v_m_u2082_23_);
v_c_u2082_24_ = lean_ctor_get(v_t_5_, 5);
lean_inc_ref(v_c_u2082_24_);
lean_dec_ref_known(v_t_5_, 6);
v___x_25_ = lean_apply_6(v_k_6_, v_k_u2081_19_, v_m_u2081_20_, v_c_u2081_21_, v_k_u2082_22_, v_m_u2082_23_, v_c_u2082_24_);
return v___x_25_;
}
case 3:
{
lean_object* v_k_u2081_26_; lean_object* v_c_u2081_27_; lean_object* v_k_u2082_28_; lean_object* v_m_u2082_29_; lean_object* v_c_u2082_30_; lean_object* v___x_31_; 
v_k_u2081_26_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_k_u2081_26_);
v_c_u2081_27_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_c_u2081_27_);
v_k_u2082_28_ = lean_ctor_get(v_t_5_, 2);
lean_inc(v_k_u2082_28_);
v_m_u2082_29_ = lean_ctor_get(v_t_5_, 3);
lean_inc(v_m_u2082_29_);
v_c_u2082_30_ = lean_ctor_get(v_t_5_, 4);
lean_inc_ref(v_c_u2082_30_);
lean_dec_ref_known(v_t_5_, 5);
v___x_31_ = lean_apply_5(v_k_6_, v_k_u2081_26_, v_c_u2081_27_, v_k_u2082_28_, v_m_u2082_29_, v_c_u2082_30_);
return v___x_31_;
}
case 6:
{
lean_object* v_a_32_; lean_object* v_b_33_; lean_object* v_c_u2081_34_; lean_object* v_c_u2082_35_; lean_object* v___x_36_; 
v_a_32_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_32_);
v_b_33_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_b_33_);
v_c_u2081_34_ = lean_ctor_get(v_t_5_, 2);
lean_inc_ref(v_c_u2081_34_);
v_c_u2082_35_ = lean_ctor_get(v_t_5_, 3);
lean_inc_ref(v_c_u2082_35_);
lean_dec_ref_known(v_t_5_, 4);
v___x_36_ = lean_apply_4(v_k_6_, v_a_32_, v_b_33_, v_c_u2081_34_, v_c_u2082_35_);
return v___x_36_;
}
case 7:
{
lean_object* v_k_37_; lean_object* v_c_u2081_38_; lean_object* v_c_u2082_39_; lean_object* v___x_40_; 
v_k_37_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_k_37_);
v_c_u2081_38_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_c_u2081_38_);
v_c_u2082_39_ = lean_ctor_get(v_t_5_, 2);
lean_inc_ref(v_c_u2082_39_);
lean_dec_ref_known(v_t_5_, 3);
v___x_40_ = lean_apply_3(v_k_6_, v_k_37_, v_c_u2081_38_, v_c_u2082_39_);
return v___x_40_;
}
default: 
{
lean_object* v_k_41_; lean_object* v_e_42_; lean_object* v___x_43_; 
v_k_41_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_k_41_);
v_e_42_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_e_42_);
lean_dec_ref(v_t_5_);
v___x_43_ = lean_apply_2(v_k_6_, v_k_41_, v_e_42_);
return v___x_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim(lean_object* v_motive__2_44_, lean_object* v_ctorIdx_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_k_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_46_, v_k_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___boxed(lean_object* v_motive__2_50_, lean_object* v_ctorIdx_51_, lean_object* v_t_52_, lean_object* v_h_53_, lean_object* v_k_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim(v_motive__2_50_, v_ctorIdx_51_, v_t_52_, v_h_53_, v_k_54_);
lean_dec(v_ctorIdx_51_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_core_elim___redArg(lean_object* v_t_56_, lean_object* v_core_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_56_, v_core_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_core_elim(lean_object* v_motive__2_59_, lean_object* v_t_60_, lean_object* v_h_61_, lean_object* v_core_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_60_, v_core_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_coreS_elim___redArg(lean_object* v_t_64_, lean_object* v_coreS_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_64_, v_coreS_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_coreS_elim(lean_object* v_motive__2_67_, lean_object* v_t_68_, lean_object* v_h_69_, lean_object* v_coreS_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_68_, v_coreS_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_superpose_elim___redArg(lean_object* v_t_72_, lean_object* v_superpose_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_72_, v_superpose_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_superpose_elim(lean_object* v_motive__2_75_, lean_object* v_t_76_, lean_object* v_h_77_, lean_object* v_superpose_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_76_, v_superpose_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_simp_elim___redArg(lean_object* v_t_80_, lean_object* v_simp_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_80_, v_simp_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_simp_elim(lean_object* v_motive__2_83_, lean_object* v_t_84_, lean_object* v_h_85_, lean_object* v_simp_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_84_, v_simp_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_mul_elim___redArg(lean_object* v_t_88_, lean_object* v_mul_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_88_, v_mul_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_mul_elim(lean_object* v_motive__2_91_, lean_object* v_t_92_, lean_object* v_h_93_, lean_object* v_mul_94_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_92_, v_mul_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_div_elim___redArg(lean_object* v_t_96_, lean_object* v_div_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_96_, v_div_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_div_elim(lean_object* v_motive__2_99_, lean_object* v_t_100_, lean_object* v_h_101_, lean_object* v_div_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_100_, v_div_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_gcd_elim___redArg(lean_object* v_t_104_, lean_object* v_gcd_105_){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_104_, v_gcd_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_gcd_elim(lean_object* v_motive__2_107_, lean_object* v_t_108_, lean_object* v_h_109_, lean_object* v_gcd_110_){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_108_, v_gcd_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_numEq0_elim___redArg(lean_object* v_t_112_, lean_object* v_numEq0_113_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_112_, v_numEq0_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_numEq0_elim(lean_object* v_motive__2_115_, lean_object* v_t_116_, lean_object* v_h_117_, lean_object* v_numEq0_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstrProof_ctorElim___redArg(v_t_116_, v_numEq0_118_);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__2(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = lean_box(0);
v___x_124_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__1));
v___x_125_ = l_Lean_Expr_const___override(v___x_124_, v___x_123_);
return v___x_125_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = l_Lean_Grind_CommRing_instInhabitedExpr_default;
v___x_127_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__2);
v___x_128_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
lean_ctor_set(v___x_128_, 1, v___x_127_);
lean_ctor_set(v___x_128_, 2, v___x_126_);
lean_ctor_set(v___x_128_, 3, v___x_126_);
return v___x_128_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof(void){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3);
return v___x_129_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr___closed__0(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_130_ = lean_unsigned_to_nat(0u);
v___x_131_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof___closed__3);
v___x_132_ = l_Lean_Grind_CommRing_instInhabitedPoly_default;
v___x_133_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
lean_ctor_set(v___x_133_, 1, v___x_131_);
lean_ctor_set(v___x_133_, 2, v___x_130_);
lean_ctor_set(v___x_133_, 3, v___x_130_);
return v___x_133_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr(void){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr___closed__0);
return v___x_134_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(lean_object* v_c_u2081_135_, lean_object* v_c_u2082_136_){
_start:
{
lean_object* v_p_137_; lean_object* v_sugar_138_; lean_object* v_id_139_; lean_object* v_p_140_; lean_object* v_sugar_141_; lean_object* v_id_142_; uint8_t v___x_143_; 
v_p_137_ = lean_ctor_get(v_c_u2081_135_, 0);
v_sugar_138_ = lean_ctor_get(v_c_u2081_135_, 2);
v_id_139_ = lean_ctor_get(v_c_u2081_135_, 3);
v_p_140_ = lean_ctor_get(v_c_u2082_136_, 0);
v_sugar_141_ = lean_ctor_get(v_c_u2082_136_, 2);
v_id_142_ = lean_ctor_get(v_c_u2082_136_, 3);
v___x_143_ = lean_nat_dec_lt(v_sugar_138_, v_sugar_141_);
if (v___x_143_ == 0)
{
uint8_t v___x_144_; 
v___x_144_ = lean_nat_dec_eq(v_sugar_138_, v_sugar_141_);
if (v___x_144_ == 0)
{
uint8_t v___x_145_; 
v___x_145_ = 2;
return v___x_145_;
}
else
{
lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_146_ = l_Lean_Grind_CommRing_Poly_degree(v_p_137_);
v___x_147_ = l_Lean_Grind_CommRing_Poly_degree(v_p_140_);
v___x_148_ = lean_nat_dec_lt(v___x_146_, v___x_147_);
if (v___x_148_ == 0)
{
uint8_t v___x_149_; 
v___x_149_ = lean_nat_dec_eq(v___x_146_, v___x_147_);
lean_dec(v___x_147_);
lean_dec(v___x_146_);
if (v___x_149_ == 0)
{
uint8_t v___x_150_; 
v___x_150_ = 2;
return v___x_150_;
}
else
{
uint8_t v___x_151_; 
v___x_151_ = lean_nat_dec_lt(v_id_139_, v_id_142_);
if (v___x_151_ == 0)
{
uint8_t v___x_152_; 
v___x_152_ = lean_nat_dec_eq(v_id_139_, v_id_142_);
if (v___x_152_ == 0)
{
uint8_t v___x_153_; 
v___x_153_ = 2;
return v___x_153_;
}
else
{
uint8_t v___x_154_; 
v___x_154_ = 1;
return v___x_154_;
}
}
else
{
uint8_t v___x_155_; 
v___x_155_ = 0;
return v___x_155_;
}
}
}
else
{
uint8_t v___x_156_; 
lean_dec(v___x_147_);
lean_dec(v___x_146_);
v___x_156_ = 0;
return v___x_156_;
}
}
}
else
{
uint8_t v___x_157_; 
v___x_157_ = 0;
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare___boxed(lean_object* v_c_u2081_158_, lean_object* v_c_u2082_159_){
_start:
{
uint8_t v_res_160_; lean_object* v_r_161_; 
v_res_160_ = l_Lean_Meta_Grind_Arith_CommRing_EqCnstr_compare(v_c_u2081_158_, v_c_u2082_159_);
lean_dec_ref(v_c_u2082_159_);
lean_dec_ref(v_c_u2081_158_);
v_r_161_ = lean_box(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorIdx___impl(lean_object* v_x_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = lean_obj_tag_nat(v_x_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorIdx___impl___boxed(lean_object* v_x_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorIdx___impl(v_x_164_);
lean_dec_ref(v_x_164_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(lean_object* v_t_166_, lean_object* v_k_167_){
_start:
{
switch(lean_ptr_tag(v_t_166_))
{
case 0:
{
lean_object* v_p_168_; lean_object* v___x_169_; 
v_p_168_ = lean_ctor_get(v_t_166_, 0);
lean_inc_ref(v_p_168_);
lean_dec_ref_known(v_t_166_, 1);
v___x_169_ = lean_apply_1(v_k_167_, v_p_168_);
return v___x_169_;
}
case 1:
{
lean_object* v_p_170_; lean_object* v_k_u2081_171_; lean_object* v_d_172_; lean_object* v_k_u2082_173_; lean_object* v_m_u2082_174_; lean_object* v_c_175_; lean_object* v___x_176_; 
v_p_170_ = lean_ctor_get(v_t_166_, 0);
lean_inc_ref(v_p_170_);
v_k_u2081_171_ = lean_ctor_get(v_t_166_, 1);
lean_inc(v_k_u2081_171_);
v_d_172_ = lean_ctor_get(v_t_166_, 2);
lean_inc_ref(v_d_172_);
v_k_u2082_173_ = lean_ctor_get(v_t_166_, 3);
lean_inc(v_k_u2082_173_);
v_m_u2082_174_ = lean_ctor_get(v_t_166_, 4);
lean_inc(v_m_u2082_174_);
v_c_175_ = lean_ctor_get(v_t_166_, 5);
lean_inc_ref(v_c_175_);
lean_dec_ref_known(v_t_166_, 6);
v___x_176_ = lean_apply_6(v_k_167_, v_p_170_, v_k_u2081_171_, v_d_172_, v_k_u2082_173_, v_m_u2082_174_, v_c_175_);
return v___x_176_;
}
case 2:
{
lean_object* v_p_177_; lean_object* v_d_178_; lean_object* v_c_179_; lean_object* v___x_180_; 
v_p_177_ = lean_ctor_get(v_t_166_, 0);
lean_inc_ref(v_p_177_);
v_d_178_ = lean_ctor_get(v_t_166_, 1);
lean_inc_ref(v_d_178_);
v_c_179_ = lean_ctor_get(v_t_166_, 2);
lean_inc_ref(v_c_179_);
lean_dec_ref_known(v_t_166_, 3);
v___x_180_ = lean_apply_3(v_k_167_, v_p_177_, v_d_178_, v_c_179_);
return v___x_180_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim(lean_object* v_motive_181_, lean_object* v_ctorIdx_182_, lean_object* v_t_183_, lean_object* v_h_184_, lean_object* v_k_185_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_183_, v_k_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___boxed(lean_object* v_motive_187_, lean_object* v_ctorIdx_188_, lean_object* v_t_189_, lean_object* v_h_190_, lean_object* v_k_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim(v_motive_187_, v_ctorIdx_188_, v_t_189_, v_h_190_, v_k_191_);
lean_dec(v_ctorIdx_188_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_input_elim___redArg(lean_object* v_t_193_, lean_object* v_input_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_193_, v_input_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_input_elim(lean_object* v_motive_196_, lean_object* v_t_197_, lean_object* v_h_198_, lean_object* v_input_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_197_, v_input_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_step_elim___redArg(lean_object* v_t_201_, lean_object* v_step_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_201_, v_step_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_step_elim(lean_object* v_motive_204_, lean_object* v_t_205_, lean_object* v_h_206_, lean_object* v_step_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_205_, v_step_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_normEq0_elim___redArg(lean_object* v_t_209_, lean_object* v_normEq0_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_209_, v_normEq0_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_normEq0_elim(lean_object* v_motive_212_, lean_object* v_t_213_, lean_object* v_h_214_, lean_object* v_normEq0_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_ctorElim___redArg(v_t_213_, v_normEq0_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_p(lean_object* v_x_217_){
_start:
{
lean_object* v_p_218_; 
v_p_218_ = lean_ctor_get(v_x_217_, 0);
lean_inc_ref(v_p_218_);
return v_p_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_p___boxed(lean_object* v_x_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l_Lean_Meta_Grind_Arith_CommRing_PolyDerivation_p(v_x_219_);
lean_dec_ref(v_x_219_);
return v_res_220_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0(void){
_start:
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_221_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__1(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0);
v___x_223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
return v___x_223_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__2(void){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_224_ = lean_unsigned_to_nat(32u);
v___x_225_ = lean_mk_empty_array_with_capacity(v___x_224_);
v___x_226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
return v___x_226_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3(void){
_start:
{
size_t v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_227_ = ((size_t)5ULL);
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = lean_unsigned_to_nat(32u);
v___x_230_ = lean_mk_empty_array_with_capacity(v___x_229_);
v___x_231_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__2);
v___x_232_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set(v___x_232_, 1, v___x_230_);
lean_ctor_set(v___x_232_, 2, v___x_228_);
lean_ctor_set(v___x_232_, 3, v___x_228_);
lean_ctor_set_usize(v___x_232_, 4, v___x_227_);
return v___x_232_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3);
v___x_234_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__1);
v___x_235_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
lean_ctor_set(v___x_235_, 1, v___x_233_);
lean_ctor_set(v___x_235_, 2, v___x_234_);
return v___x_235_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default(void){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4);
return v___x_236_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState(void){
_start:
{
lean_object* v___x_237_; 
v___x_237_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default;
return v___x_237_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0);
v___x_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg(){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___boxed(lean_object* v___dummy_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg();
return v_res_243_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0(void){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg();
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0(lean_object* v_00_u03b2_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0);
return v___x_246_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__0);
v___x_248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
return v___x_248_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1(void){
_start:
{
uint8_t v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_249_ = 0;
v___x_250_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___closed__0);
v___x_251_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0);
v___x_252_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3);
v___x_253_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
lean_ctor_set(v___x_253_, 2, v___x_251_);
lean_ctor_set(v___x_253_, 3, v___x_250_);
lean_ctor_set(v___x_253_, 4, v___x_252_);
lean_ctor_set_uint8(v___x_253_, sizeof(void*)*5, v___x_249_);
return v___x_253_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default(void){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1);
return v___x_254_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState(void){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default;
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___redArg(){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default_spec__0___redArg___closed__0);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___redArg___boxed(lean_object* v___dummy_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___redArg();
return v_res_259_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0(void){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___redArg();
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0(lean_object* v_00_u03b2_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0);
return v___x_262_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__0(void){
_start:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_263_ = lean_unsigned_to_nat(32u);
v___x_264_ = lean_mk_empty_array_with_capacity(v___x_263_);
v___x_265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
return v___x_265_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__1(void){
_start:
{
size_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_266_ = ((size_t)5ULL);
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = lean_unsigned_to_nat(32u);
v___x_269_ = lean_mk_empty_array_with_capacity(v___x_268_);
v___x_270_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__0);
v___x_271_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_271_, 0, v___x_270_);
lean_ctor_set(v___x_271_, 1, v___x_269_);
lean_ctor_set(v___x_271_, 2, v___x_267_);
lean_ctor_set(v___x_271_, 3, v___x_267_);
lean_ctor_set_usize(v___x_271_, 4, v___x_266_);
return v___x_271_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__2(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_272_ = lean_box(0);
v___x_273_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0);
v___x_274_ = 0;
v___x_275_ = lean_box(0);
v___x_276_ = lean_box(1);
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__1);
v___x_279_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default;
v___x_280_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v___x_278_);
lean_ctor_set(v___x_280_, 2, v___x_277_);
lean_ctor_set(v___x_280_, 3, v___x_277_);
lean_ctor_set(v___x_280_, 4, v___x_276_);
lean_ctor_set(v___x_280_, 5, v___x_275_);
lean_ctor_set(v___x_280_, 6, v___x_278_);
lean_ctor_set(v___x_280_, 7, v___x_273_);
lean_ctor_set(v___x_280_, 8, v___x_277_);
lean_ctor_set(v___x_280_, 9, v___x_272_);
lean_ctor_set_uint8(v___x_280_, sizeof(void*)*10, v___x_274_);
lean_ctor_set_uint8(v___x_280_, sizeof(void*)*10 + 1, v___x_274_);
return v___x_280_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default(void){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__2, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default___closed__2);
return v___x_281_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState(void){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
return v___x_282_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1(void){
_start:
{
uint8_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_285_ = 0;
v___x_286_ = lean_unsigned_to_nat(0u);
v___x_287_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__0);
v___x_288_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__0));
v___x_289_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_287_);
lean_ctor_set(v___x_289_, 2, v___x_288_);
lean_ctor_set(v___x_289_, 3, v___x_287_);
lean_ctor_set(v___x_289_, 4, v___x_288_);
lean_ctor_set(v___x_289_, 5, v___x_287_);
lean_ctor_set(v___x_289_, 6, v___x_288_);
lean_ctor_set(v___x_289_, 7, v___x_287_);
lean_ctor_set(v___x_289_, 8, v___x_286_);
lean_ctor_set_uint8(v___x_289_, sizeof(void*)*9, v___x_285_);
return v___x_289_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default(void){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1);
return v___x_290_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState(void){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default;
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_(lean_object* v___x_292_){
_start:
{
lean_object* v___x_294_; 
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_292_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2____boxed(lean_object* v___x_295_, lean_object* v___y_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_(v___x_295_);
return v_res_297_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_298_; lean_object* v___f_299_; 
v___x_298_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default___closed__1);
v___f_299_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_299_, 0, v___x_298_);
return v___f_299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_301_; lean_object* v___x_302_; 
v___f_301_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_);
v___x_302_ = l_Lean_Meta_Grind_registerSolverExtension___redArg(v___f_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2____boxed(lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_();
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_309_ = l_Lean_Meta_Grind_SolverExtension_getState___redArg(v___x_308_, v_a_305_, v_a_306_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg___boxed(lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_310_, v_a_311_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27(lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_314_, v_a_322_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_get_x27___boxed(lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lean_Meta_Grind_Arith_CommRing_get_x27(v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec(v_a_326_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27___redArg(lean_object* v_f_338_, lean_object* v_a_339_){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_342_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_341_, v_f_338_, v_a_339_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27___redArg___boxed(lean_object* v_f_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Lean_Meta_Grind_Arith_CommRing_modify_x27___redArg(v_f_343_, v_a_344_);
lean_dec(v_a_344_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27(lean_object* v_f_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
v___x_360_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_359_, v_f_347_, v_a_348_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_modify_x27___boxed(lean_object* v_f_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lean_Meta_Grind_Arith_CommRing_modify_x27(v_f_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
lean_dec(v_a_371_);
lean_dec_ref(v_a_370_);
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
lean_dec(v_a_365_);
lean_dec_ref(v_a_364_);
lean_dec(v_a_363_);
lean_dec(v_a_362_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___redArg(lean_object* v_inst_374_, lean_object* v_a_375_, lean_object* v_i_376_, lean_object* v_f_377_){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_378_ = lean_unsigned_to_nat(1u);
v___x_379_ = lean_nat_add(v_i_376_, v___x_378_);
v___x_380_ = l_Array_rightpad___redArg(v___x_379_, v_inst_374_, v_a_375_);
lean_dec(v___x_379_);
v___x_381_ = lean_array_get_size(v___x_380_);
v___x_382_ = lean_nat_dec_lt(v_i_376_, v___x_381_);
if (v___x_382_ == 0)
{
lean_dec(v_f_377_);
return v___x_380_;
}
else
{
lean_object* v_xs_383_; lean_object* v_v_384_; lean_object* v___x_385_; lean_object* v_xs_x27_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_xs_383_ = lean_ensure_exclusive_array(v___x_380_);
v_v_384_ = lean_array_fget_borrowed(v_xs_383_, v_i_376_);
v___x_385_ = lean_box(0);
v_xs_x27_386_ = lean_array_fset_exclusive_no_dec(v_xs_383_, v_i_376_, v___x_385_);
v___x_387_ = lean_apply_1(v_f_377_, v_v_384_);
v___x_388_ = lean_array_fset(v_xs_x27_386_, v_i_376_, v___x_387_);
return v___x_388_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___redArg___boxed(lean_object* v_inst_389_, lean_object* v_a_390_, lean_object* v_i_391_, lean_object* v_f_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___redArg(v_inst_389_, v_a_390_, v_i_391_, v_f_392_);
lean_dec(v_i_391_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify(lean_object* v_00_u03b1_394_, lean_object* v_inst_395_, lean_object* v_a_396_, lean_object* v_i_397_, lean_object* v_f_398_){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; 
v___x_399_ = lean_unsigned_to_nat(1u);
v___x_400_ = lean_nat_add(v_i_397_, v___x_399_);
v___x_401_ = l_Array_rightpad___redArg(v___x_400_, v_inst_395_, v_a_396_);
lean_dec(v___x_400_);
v___x_402_ = lean_array_get_size(v___x_401_);
v___x_403_ = lean_nat_dec_lt(v_i_397_, v___x_402_);
if (v___x_403_ == 0)
{
lean_dec(v_f_398_);
return v___x_401_;
}
else
{
lean_object* v_xs_404_; lean_object* v_v_405_; lean_object* v___x_406_; lean_object* v_xs_x27_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v_xs_404_ = lean_ensure_exclusive_array(v___x_401_);
v_v_405_ = lean_array_fget_borrowed(v_xs_404_, v_i_397_);
v___x_406_ = lean_box(0);
v_xs_x27_407_ = lean_array_fset_exclusive_no_dec(v_xs_404_, v_i_397_, v___x_406_);
v___x_408_ = lean_apply_1(v_f_398_, v_v_405_);
v___x_409_ = lean_array_fset(v_xs_x27_407_, v_i_397_, v___x_408_);
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify___boxed(lean_object* v_00_u03b1_410_, lean_object* v_inst_411_, lean_object* v_a_412_, lean_object* v_i_413_, lean_object* v_f_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_padAndModify(v_00_u03b1_410_, v_inst_411_, v_a_412_, v_i_413_, v_f_414_);
lean_dec(v_i_413_);
return v_res_415_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_State_getRing___closed__0(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_416_ = lean_box(0);
v___x_417_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default_spec__0___closed__0);
v___x_418_ = 0;
v___x_419_ = lean_box(0);
v___x_420_ = lean_box(1);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__3);
v___x_423_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1);
v___x_424_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_424_, 0, v___x_423_);
lean_ctor_set(v___x_424_, 1, v___x_422_);
lean_ctor_set(v___x_424_, 2, v___x_421_);
lean_ctor_set(v___x_424_, 3, v___x_421_);
lean_ctor_set(v___x_424_, 4, v___x_420_);
lean_ctor_set(v___x_424_, 5, v___x_419_);
lean_ctor_set(v___x_424_, 6, v___x_422_);
lean_ctor_set(v___x_424_, 7, v___x_417_);
lean_ctor_set(v___x_424_, 8, v___x_421_);
lean_ctor_set(v___x_424_, 9, v___x_416_);
lean_ctor_set_uint8(v___x_424_, sizeof(void*)*10, v___x_418_);
lean_ctor_set_uint8(v___x_424_, sizeof(void*)*10 + 1, v___x_418_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getRing(lean_object* v_s_425_, lean_object* v_ringId_426_){
_start:
{
lean_object* v_rings_427_; lean_object* v___x_428_; lean_object* v___x_429_; uint8_t v___x_430_; 
v_rings_427_ = lean_ctor_get(v_s_425_, 0);
v___x_428_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_State_getRing___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_State_getRing___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_State_getRing___closed__0);
v___x_429_ = lean_array_get_size(v_rings_427_);
v___x_430_ = lean_nat_dec_lt(v_ringId_426_, v___x_429_);
if (v___x_430_ == 0)
{
return v___x_428_;
}
else
{
lean_object* v___x_431_; 
v___x_431_ = lean_array_fget_borrowed(v_rings_427_, v_ringId_426_);
lean_inc(v___x_431_);
return v___x_431_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getRing___boxed(lean_object* v_s_432_, lean_object* v_ringId_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_Lean_Meta_Grind_Arith_CommRing_State_getRing(v_s_432_, v_ringId_433_);
lean_dec(v_ringId_433_);
lean_dec_ref(v_s_432_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyRing(lean_object* v_s_435_, lean_object* v_ringId_436_, lean_object* v_f_437_){
_start:
{
lean_object* v_rings_438_; lean_object* v_exprToRingId_439_; lean_object* v_semirings_440_; lean_object* v_exprToSemiringId_441_; lean_object* v_ncRings_442_; lean_object* v_exprToNCRingId_443_; lean_object* v_ncSemirings_444_; lean_object* v_exprToNCSemiringId_445_; lean_object* v_steps_446_; uint8_t v_reportedMaxDegreeIssue_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_469_; 
v_rings_438_ = lean_ctor_get(v_s_435_, 0);
v_exprToRingId_439_ = lean_ctor_get(v_s_435_, 1);
v_semirings_440_ = lean_ctor_get(v_s_435_, 2);
v_exprToSemiringId_441_ = lean_ctor_get(v_s_435_, 3);
v_ncRings_442_ = lean_ctor_get(v_s_435_, 4);
v_exprToNCRingId_443_ = lean_ctor_get(v_s_435_, 5);
v_ncSemirings_444_ = lean_ctor_get(v_s_435_, 6);
v_exprToNCSemiringId_445_ = lean_ctor_get(v_s_435_, 7);
v_steps_446_ = lean_ctor_get(v_s_435_, 8);
v_reportedMaxDegreeIssue_447_ = lean_ctor_get_uint8(v_s_435_, sizeof(void*)*9);
v_isSharedCheck_469_ = !lean_is_exclusive(v_s_435_);
if (v_isSharedCheck_469_ == 0)
{
v___x_449_ = v_s_435_;
v_isShared_450_ = v_isSharedCheck_469_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_steps_446_);
lean_inc(v_exprToNCSemiringId_445_);
lean_inc(v_ncSemirings_444_);
lean_inc(v_exprToNCRingId_443_);
lean_inc(v_ncRings_442_);
lean_inc(v_exprToSemiringId_441_);
lean_inc(v_semirings_440_);
lean_inc(v_exprToRingId_439_);
lean_inc(v_rings_438_);
lean_dec(v_s_435_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_469_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v___x_451_ = lean_unsigned_to_nat(1u);
v___x_452_ = lean_nat_add(v_ringId_436_, v___x_451_);
v___x_453_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default;
v___x_454_ = l_Array_rightpad___redArg(v___x_452_, v___x_453_, v_rings_438_);
lean_dec(v___x_452_);
v___x_455_ = lean_array_get_size(v___x_454_);
v___x_456_ = lean_nat_dec_lt(v_ringId_436_, v___x_455_);
if (v___x_456_ == 0)
{
lean_object* v___x_458_; 
lean_dec_ref(v_f_437_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_454_);
v___x_458_ = v___x_449_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_454_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_exprToRingId_439_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v_semirings_440_);
lean_ctor_set(v_reuseFailAlloc_459_, 3, v_exprToSemiringId_441_);
lean_ctor_set(v_reuseFailAlloc_459_, 4, v_ncRings_442_);
lean_ctor_set(v_reuseFailAlloc_459_, 5, v_exprToNCRingId_443_);
lean_ctor_set(v_reuseFailAlloc_459_, 6, v_ncSemirings_444_);
lean_ctor_set(v_reuseFailAlloc_459_, 7, v_exprToNCSemiringId_445_);
lean_ctor_set(v_reuseFailAlloc_459_, 8, v_steps_446_);
lean_ctor_set_uint8(v_reuseFailAlloc_459_, sizeof(void*)*9, v_reportedMaxDegreeIssue_447_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
else
{
lean_object* v_xs_460_; lean_object* v_v_461_; lean_object* v___x_462_; lean_object* v_xs_x27_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_467_; 
v_xs_460_ = lean_ensure_exclusive_array(v___x_454_);
v_v_461_ = lean_array_fget_borrowed(v_xs_460_, v_ringId_436_);
v___x_462_ = lean_box(0);
v_xs_x27_463_ = lean_array_fset_exclusive_no_dec(v_xs_460_, v_ringId_436_, v___x_462_);
v___x_464_ = lean_apply_1(v_f_437_, v_v_461_);
v___x_465_ = lean_array_fset(v_xs_x27_463_, v_ringId_436_, v___x_464_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_465_);
v___x_467_ = v___x_449_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_exprToRingId_439_);
lean_ctor_set(v_reuseFailAlloc_468_, 2, v_semirings_440_);
lean_ctor_set(v_reuseFailAlloc_468_, 3, v_exprToSemiringId_441_);
lean_ctor_set(v_reuseFailAlloc_468_, 4, v_ncRings_442_);
lean_ctor_set(v_reuseFailAlloc_468_, 5, v_exprToNCRingId_443_);
lean_ctor_set(v_reuseFailAlloc_468_, 6, v_ncSemirings_444_);
lean_ctor_set(v_reuseFailAlloc_468_, 7, v_exprToNCSemiringId_445_);
lean_ctor_set(v_reuseFailAlloc_468_, 8, v_steps_446_);
lean_ctor_set_uint8(v_reuseFailAlloc_468_, sizeof(void*)*9, v_reportedMaxDegreeIssue_447_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyRing___boxed(lean_object* v_s_470_, lean_object* v_ringId_471_, lean_object* v_f_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_Lean_Meta_Grind_Arith_CommRing_State_modifyRing(v_s_470_, v_ringId_471_, v_f_472_);
lean_dec(v_ringId_471_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getSemiring(lean_object* v_s_474_, lean_object* v_semiringId_475_){
_start:
{
lean_object* v_semirings_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; uint8_t v___x_480_; 
v_semirings_476_ = lean_ctor_get(v_s_474_, 2);
v___x_477_ = lean_unsigned_to_nat(32u);
v___x_478_ = lean_mk_empty_array_with_capacity(v___x_477_);
lean_dec_ref(v___x_478_);
v___x_479_ = lean_array_get_size(v_semirings_476_);
v___x_480_ = lean_nat_dec_lt(v_semiringId_475_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; 
v___x_481_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4);
return v___x_481_;
}
else
{
lean_object* v___x_482_; 
v___x_482_ = lean_array_fget_borrowed(v_semirings_476_, v_semiringId_475_);
lean_inc(v___x_482_);
return v___x_482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getSemiring___boxed(lean_object* v_s_483_, lean_object* v_semiringId_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_Lean_Meta_Grind_Arith_CommRing_State_getSemiring(v_s_483_, v_semiringId_484_);
lean_dec(v_semiringId_484_);
lean_dec_ref(v_s_483_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifySemiring(lean_object* v_s_486_, lean_object* v_semiringId_487_, lean_object* v_f_488_){
_start:
{
lean_object* v_rings_489_; lean_object* v_exprToRingId_490_; lean_object* v_semirings_491_; lean_object* v_exprToSemiringId_492_; lean_object* v_ncRings_493_; lean_object* v_exprToNCRingId_494_; lean_object* v_ncSemirings_495_; lean_object* v_exprToNCSemiringId_496_; lean_object* v_steps_497_; uint8_t v_reportedMaxDegreeIssue_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_520_; 
v_rings_489_ = lean_ctor_get(v_s_486_, 0);
v_exprToRingId_490_ = lean_ctor_get(v_s_486_, 1);
v_semirings_491_ = lean_ctor_get(v_s_486_, 2);
v_exprToSemiringId_492_ = lean_ctor_get(v_s_486_, 3);
v_ncRings_493_ = lean_ctor_get(v_s_486_, 4);
v_exprToNCRingId_494_ = lean_ctor_get(v_s_486_, 5);
v_ncSemirings_495_ = lean_ctor_get(v_s_486_, 6);
v_exprToNCSemiringId_496_ = lean_ctor_get(v_s_486_, 7);
v_steps_497_ = lean_ctor_get(v_s_486_, 8);
v_reportedMaxDegreeIssue_498_ = lean_ctor_get_uint8(v_s_486_, sizeof(void*)*9);
v_isSharedCheck_520_ = !lean_is_exclusive(v_s_486_);
if (v_isSharedCheck_520_ == 0)
{
v___x_500_ = v_s_486_;
v_isShared_501_ = v_isSharedCheck_520_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_steps_497_);
lean_inc(v_exprToNCSemiringId_496_);
lean_inc(v_ncSemirings_495_);
lean_inc(v_exprToNCRingId_494_);
lean_inc(v_ncRings_493_);
lean_inc(v_exprToSemiringId_492_);
lean_inc(v_semirings_491_);
lean_inc(v_exprToRingId_490_);
lean_inc(v_rings_489_);
lean_dec(v_s_486_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_520_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_502_ = lean_unsigned_to_nat(1u);
v___x_503_ = lean_nat_add(v_semiringId_487_, v___x_502_);
v___x_504_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default;
v___x_505_ = l_Array_rightpad___redArg(v___x_503_, v___x_504_, v_semirings_491_);
lean_dec(v___x_503_);
v___x_506_ = lean_array_get_size(v___x_505_);
v___x_507_ = lean_nat_dec_lt(v_semiringId_487_, v___x_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_509_; 
lean_dec_ref(v_f_488_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 2, v___x_505_);
v___x_509_ = v___x_500_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_rings_489_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_exprToRingId_490_);
lean_ctor_set(v_reuseFailAlloc_510_, 2, v___x_505_);
lean_ctor_set(v_reuseFailAlloc_510_, 3, v_exprToSemiringId_492_);
lean_ctor_set(v_reuseFailAlloc_510_, 4, v_ncRings_493_);
lean_ctor_set(v_reuseFailAlloc_510_, 5, v_exprToNCRingId_494_);
lean_ctor_set(v_reuseFailAlloc_510_, 6, v_ncSemirings_495_);
lean_ctor_set(v_reuseFailAlloc_510_, 7, v_exprToNCSemiringId_496_);
lean_ctor_set(v_reuseFailAlloc_510_, 8, v_steps_497_);
lean_ctor_set_uint8(v_reuseFailAlloc_510_, sizeof(void*)*9, v_reportedMaxDegreeIssue_498_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
else
{
lean_object* v_xs_511_; lean_object* v_v_512_; lean_object* v___x_513_; lean_object* v_xs_x27_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v_xs_511_ = lean_ensure_exclusive_array(v___x_505_);
v_v_512_ = lean_array_fget_borrowed(v_xs_511_, v_semiringId_487_);
v___x_513_ = lean_box(0);
v_xs_x27_514_ = lean_array_fset_exclusive_no_dec(v_xs_511_, v_semiringId_487_, v___x_513_);
v___x_515_ = lean_apply_1(v_f_488_, v_v_512_);
v___x_516_ = lean_array_fset(v_xs_x27_514_, v_semiringId_487_, v___x_515_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 2, v___x_516_);
v___x_518_ = v___x_500_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_rings_489_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_exprToRingId_490_);
lean_ctor_set(v_reuseFailAlloc_519_, 2, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_519_, 3, v_exprToSemiringId_492_);
lean_ctor_set(v_reuseFailAlloc_519_, 4, v_ncRings_493_);
lean_ctor_set(v_reuseFailAlloc_519_, 5, v_exprToNCRingId_494_);
lean_ctor_set(v_reuseFailAlloc_519_, 6, v_ncSemirings_495_);
lean_ctor_set(v_reuseFailAlloc_519_, 7, v_exprToNCSemiringId_496_);
lean_ctor_set(v_reuseFailAlloc_519_, 8, v_steps_497_);
lean_ctor_set_uint8(v_reuseFailAlloc_519_, sizeof(void*)*9, v_reportedMaxDegreeIssue_498_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifySemiring___boxed(lean_object* v_s_521_, lean_object* v_semiringId_522_, lean_object* v_f_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Lean_Meta_Grind_Arith_CommRing_State_modifySemiring(v_s_521_, v_semiringId_522_, v_f_523_);
lean_dec(v_semiringId_522_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCRing(lean_object* v_s_525_, lean_object* v_ringId_526_){
_start:
{
lean_object* v_ncRings_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v_ncRings_527_ = lean_ctor_get(v_s_525_, 4);
v___x_528_ = lean_unsigned_to_nat(32u);
v___x_529_ = lean_mk_empty_array_with_capacity(v___x_528_);
lean_dec_ref(v___x_529_);
v___x_530_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default___closed__1);
v___x_531_ = lean_array_get_size(v_ncRings_527_);
v___x_532_ = lean_nat_dec_lt(v_ringId_526_, v___x_531_);
if (v___x_532_ == 0)
{
return v___x_530_;
}
else
{
lean_object* v___x_533_; 
v___x_533_ = lean_array_fget_borrowed(v_ncRings_527_, v_ringId_526_);
lean_inc(v___x_533_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCRing___boxed(lean_object* v_s_534_, lean_object* v_ringId_535_){
_start:
{
lean_object* v_res_536_; 
v_res_536_ = l_Lean_Meta_Grind_Arith_CommRing_State_getNCRing(v_s_534_, v_ringId_535_);
lean_dec(v_ringId_535_);
lean_dec_ref(v_s_534_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCRing(lean_object* v_s_537_, lean_object* v_ringId_538_, lean_object* v_f_539_){
_start:
{
lean_object* v_rings_540_; lean_object* v_exprToRingId_541_; lean_object* v_semirings_542_; lean_object* v_exprToSemiringId_543_; lean_object* v_ncRings_544_; lean_object* v_exprToNCRingId_545_; lean_object* v_ncSemirings_546_; lean_object* v_exprToNCSemiringId_547_; lean_object* v_steps_548_; uint8_t v_reportedMaxDegreeIssue_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_571_; 
v_rings_540_ = lean_ctor_get(v_s_537_, 0);
v_exprToRingId_541_ = lean_ctor_get(v_s_537_, 1);
v_semirings_542_ = lean_ctor_get(v_s_537_, 2);
v_exprToSemiringId_543_ = lean_ctor_get(v_s_537_, 3);
v_ncRings_544_ = lean_ctor_get(v_s_537_, 4);
v_exprToNCRingId_545_ = lean_ctor_get(v_s_537_, 5);
v_ncSemirings_546_ = lean_ctor_get(v_s_537_, 6);
v_exprToNCSemiringId_547_ = lean_ctor_get(v_s_537_, 7);
v_steps_548_ = lean_ctor_get(v_s_537_, 8);
v_reportedMaxDegreeIssue_549_ = lean_ctor_get_uint8(v_s_537_, sizeof(void*)*9);
v_isSharedCheck_571_ = !lean_is_exclusive(v_s_537_);
if (v_isSharedCheck_571_ == 0)
{
v___x_551_ = v_s_537_;
v_isShared_552_ = v_isSharedCheck_571_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_steps_548_);
lean_inc(v_exprToNCSemiringId_547_);
lean_inc(v_ncSemirings_546_);
lean_inc(v_exprToNCRingId_545_);
lean_inc(v_ncRings_544_);
lean_inc(v_exprToSemiringId_543_);
lean_inc(v_semirings_542_);
lean_inc(v_exprToRingId_541_);
lean_inc(v_rings_540_);
lean_dec(v_s_537_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_571_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
v___x_553_ = lean_unsigned_to_nat(1u);
v___x_554_ = lean_nat_add(v_ringId_538_, v___x_553_);
v___x_555_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default;
v___x_556_ = l_Array_rightpad___redArg(v___x_554_, v___x_555_, v_ncRings_544_);
lean_dec(v___x_554_);
v___x_557_ = lean_array_get_size(v___x_556_);
v___x_558_ = lean_nat_dec_lt(v_ringId_538_, v___x_557_);
if (v___x_558_ == 0)
{
lean_object* v___x_560_; 
lean_dec_ref(v_f_539_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 4, v___x_556_);
v___x_560_ = v___x_551_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_rings_540_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_exprToRingId_541_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_semirings_542_);
lean_ctor_set(v_reuseFailAlloc_561_, 3, v_exprToSemiringId_543_);
lean_ctor_set(v_reuseFailAlloc_561_, 4, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_561_, 5, v_exprToNCRingId_545_);
lean_ctor_set(v_reuseFailAlloc_561_, 6, v_ncSemirings_546_);
lean_ctor_set(v_reuseFailAlloc_561_, 7, v_exprToNCSemiringId_547_);
lean_ctor_set(v_reuseFailAlloc_561_, 8, v_steps_548_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*9, v_reportedMaxDegreeIssue_549_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
return v___x_560_;
}
}
else
{
lean_object* v_xs_562_; lean_object* v_v_563_; lean_object* v___x_564_; lean_object* v_xs_x27_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
v_xs_562_ = lean_ensure_exclusive_array(v___x_556_);
v_v_563_ = lean_array_fget_borrowed(v_xs_562_, v_ringId_538_);
v___x_564_ = lean_box(0);
v_xs_x27_565_ = lean_array_fset_exclusive_no_dec(v_xs_562_, v_ringId_538_, v___x_564_);
v___x_566_ = lean_apply_1(v_f_539_, v_v_563_);
v___x_567_ = lean_array_fset(v_xs_x27_565_, v_ringId_538_, v___x_566_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 4, v___x_567_);
v___x_569_ = v___x_551_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_rings_540_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_exprToRingId_541_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_semirings_542_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_exprToSemiringId_543_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 5, v_exprToNCRingId_545_);
lean_ctor_set(v_reuseFailAlloc_570_, 6, v_ncSemirings_546_);
lean_ctor_set(v_reuseFailAlloc_570_, 7, v_exprToNCSemiringId_547_);
lean_ctor_set(v_reuseFailAlloc_570_, 8, v_steps_548_);
lean_ctor_set_uint8(v_reuseFailAlloc_570_, sizeof(void*)*9, v_reportedMaxDegreeIssue_549_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCRing___boxed(lean_object* v_s_572_, lean_object* v_ringId_573_, lean_object* v_f_574_){
_start:
{
lean_object* v_res_575_; 
v_res_575_ = l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCRing(v_s_572_, v_ringId_573_, v_f_574_);
lean_dec(v_ringId_573_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring(lean_object* v_s_576_, lean_object* v_semiringId_577_){
_start:
{
lean_object* v_ncSemirings_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_ncSemirings_578_ = lean_ctor_get(v_s_576_, 6);
v___x_579_ = lean_unsigned_to_nat(32u);
v___x_580_ = lean_mk_empty_array_with_capacity(v___x_579_);
lean_dec_ref(v___x_580_);
v___x_581_ = lean_array_get_size(v_ncSemirings_578_);
v___x_582_ = lean_nat_dec_lt(v_semiringId_577_, v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; 
v___x_583_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4, &l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default___closed__4);
return v___x_583_;
}
else
{
lean_object* v___x_584_; 
v___x_584_ = lean_array_fget_borrowed(v_ncSemirings_578_, v_semiringId_577_);
lean_inc(v___x_584_);
return v___x_584_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring___boxed(lean_object* v_s_585_, lean_object* v_semiringId_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring(v_s_585_, v_semiringId_586_);
lean_dec(v_semiringId_586_);
lean_dec_ref(v_s_585_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCSemiring(lean_object* v_s_588_, lean_object* v_semiringId_589_, lean_object* v_f_590_){
_start:
{
lean_object* v_rings_591_; lean_object* v_exprToRingId_592_; lean_object* v_semirings_593_; lean_object* v_exprToSemiringId_594_; lean_object* v_ncRings_595_; lean_object* v_exprToNCRingId_596_; lean_object* v_ncSemirings_597_; lean_object* v_exprToNCSemiringId_598_; lean_object* v_steps_599_; uint8_t v_reportedMaxDegreeIssue_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_622_; 
v_rings_591_ = lean_ctor_get(v_s_588_, 0);
v_exprToRingId_592_ = lean_ctor_get(v_s_588_, 1);
v_semirings_593_ = lean_ctor_get(v_s_588_, 2);
v_exprToSemiringId_594_ = lean_ctor_get(v_s_588_, 3);
v_ncRings_595_ = lean_ctor_get(v_s_588_, 4);
v_exprToNCRingId_596_ = lean_ctor_get(v_s_588_, 5);
v_ncSemirings_597_ = lean_ctor_get(v_s_588_, 6);
v_exprToNCSemiringId_598_ = lean_ctor_get(v_s_588_, 7);
v_steps_599_ = lean_ctor_get(v_s_588_, 8);
v_reportedMaxDegreeIssue_600_ = lean_ctor_get_uint8(v_s_588_, sizeof(void*)*9);
v_isSharedCheck_622_ = !lean_is_exclusive(v_s_588_);
if (v_isSharedCheck_622_ == 0)
{
v___x_602_ = v_s_588_;
v_isShared_603_ = v_isSharedCheck_622_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_steps_599_);
lean_inc(v_exprToNCSemiringId_598_);
lean_inc(v_ncSemirings_597_);
lean_inc(v_exprToNCRingId_596_);
lean_inc(v_ncRings_595_);
lean_inc(v_exprToSemiringId_594_);
lean_inc(v_semirings_593_);
lean_inc(v_exprToRingId_592_);
lean_inc(v_rings_591_);
lean_dec(v_s_588_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_622_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_604_ = lean_unsigned_to_nat(1u);
v___x_605_ = lean_nat_add(v_semiringId_589_, v___x_604_);
v___x_606_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default;
v___x_607_ = l_Array_rightpad___redArg(v___x_605_, v___x_606_, v_ncSemirings_597_);
lean_dec(v___x_605_);
v___x_608_ = lean_array_get_size(v___x_607_);
v___x_609_ = lean_nat_dec_lt(v_semiringId_589_, v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_611_; 
lean_dec_ref(v_f_590_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 6, v___x_607_);
v___x_611_ = v___x_602_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_rings_591_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_exprToRingId_592_);
lean_ctor_set(v_reuseFailAlloc_612_, 2, v_semirings_593_);
lean_ctor_set(v_reuseFailAlloc_612_, 3, v_exprToSemiringId_594_);
lean_ctor_set(v_reuseFailAlloc_612_, 4, v_ncRings_595_);
lean_ctor_set(v_reuseFailAlloc_612_, 5, v_exprToNCRingId_596_);
lean_ctor_set(v_reuseFailAlloc_612_, 6, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_612_, 7, v_exprToNCSemiringId_598_);
lean_ctor_set(v_reuseFailAlloc_612_, 8, v_steps_599_);
lean_ctor_set_uint8(v_reuseFailAlloc_612_, sizeof(void*)*9, v_reportedMaxDegreeIssue_600_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
else
{
lean_object* v_xs_613_; lean_object* v_v_614_; lean_object* v___x_615_; lean_object* v_xs_x27_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_620_; 
v_xs_613_ = lean_ensure_exclusive_array(v___x_607_);
v_v_614_ = lean_array_fget_borrowed(v_xs_613_, v_semiringId_589_);
v___x_615_ = lean_box(0);
v_xs_x27_616_ = lean_array_fset_exclusive_no_dec(v_xs_613_, v_semiringId_589_, v___x_615_);
v___x_617_ = lean_apply_1(v_f_590_, v_v_614_);
v___x_618_ = lean_array_fset(v_xs_x27_616_, v_semiringId_589_, v___x_617_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 6, v___x_618_);
v___x_620_ = v___x_602_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_rings_591_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_exprToRingId_592_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_semirings_593_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v_exprToSemiringId_594_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_ncRings_595_);
lean_ctor_set(v_reuseFailAlloc_621_, 5, v_exprToNCRingId_596_);
lean_ctor_set(v_reuseFailAlloc_621_, 6, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_621_, 7, v_exprToNCSemiringId_598_);
lean_ctor_set(v_reuseFailAlloc_621_, 8, v_steps_599_);
lean_ctor_set_uint8(v_reuseFailAlloc_621_, sizeof(void*)*9, v_reportedMaxDegreeIssue_600_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCSemiring___boxed(lean_object* v_s_623_, lean_object* v_semiringId_624_, lean_object* v_f_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_Lean_Meta_Grind_Arith_CommRing_State_modifyNCSemiring(v_s_623_, v_semiringId_624_, v_f_625_);
lean_dec(v_semiringId_624_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift___redArg___lam__0(lean_object* v_modifyRingState_627_, lean_object* v_inst_628_, lean_object* v_f_629_){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = lean_apply_1(v_modifyRingState_627_, v_f_629_);
v___x_631_ = lean_apply_2(v_inst_628_, lean_box(0), v___x_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift___redArg(lean_object* v_inst_632_, lean_object* v_inst_633_){
_start:
{
lean_object* v_getRingState_634_; lean_object* v_modifyRingState_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_644_; 
v_getRingState_634_ = lean_ctor_get(v_inst_633_, 0);
v_modifyRingState_635_ = lean_ctor_get(v_inst_633_, 1);
v_isSharedCheck_644_ = !lean_is_exclusive(v_inst_633_);
if (v_isSharedCheck_644_ == 0)
{
v___x_637_ = v_inst_633_;
v_isShared_638_ = v_isSharedCheck_644_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_modifyRingState_635_);
lean_inc(v_getRingState_634_);
lean_dec(v_inst_633_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_644_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___f_639_; lean_object* v___x_640_; lean_object* v___x_642_; 
lean_inc(v_inst_632_);
v___f_639_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_639_, 0, v_modifyRingState_635_);
lean_closure_set(v___f_639_, 1, v_inst_632_);
v___x_640_ = lean_apply_2(v_inst_632_, lean_box(0), v_getRingState_634_);
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 1, v___f_639_);
lean_ctor_set(v___x_637_, 0, v___x_640_);
v___x_642_ = v___x_637_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v___f_639_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift(lean_object* v_m_645_, lean_object* v_n_646_, lean_object* v_inst_647_, lean_object* v_inst_648_){
_start:
{
lean_object* v_getRingState_649_; lean_object* v_modifyRingState_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_659_; 
v_getRingState_649_ = lean_ctor_get(v_inst_648_, 0);
v_modifyRingState_650_ = lean_ctor_get(v_inst_648_, 1);
v_isSharedCheck_659_ = !lean_is_exclusive(v_inst_648_);
if (v_isSharedCheck_659_ == 0)
{
v___x_652_ = v_inst_648_;
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_modifyRingState_650_);
lean_inc(v_getRingState_649_);
lean_dec(v_inst_648_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_659_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___f_654_; lean_object* v___x_655_; lean_object* v___x_657_; 
lean_inc(v_inst_647_);
v___f_654_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_654_, 0, v_modifyRingState_650_);
lean_closure_set(v___f_654_, 1, v_inst_647_);
v___x_655_ = lean_apply_2(v_inst_647_, lean_box(0), v_getRingState_649_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 1, v___f_654_);
lean_ctor_set(v___x_652_, 0, v___x_655_);
v___x_657_ = v___x_652_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v___f_654_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift___redArg___lam__0(lean_object* v_modifyCommRingState_660_, lean_object* v_inst_661_, lean_object* v_f_662_){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = lean_apply_1(v_modifyCommRingState_660_, v_f_662_);
v___x_664_ = lean_apply_2(v_inst_661_, lean_box(0), v___x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift___redArg(lean_object* v_inst_665_, lean_object* v_inst_666_){
_start:
{
lean_object* v_getCommRingState_667_; lean_object* v_modifyCommRingState_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_677_; 
v_getCommRingState_667_ = lean_ctor_get(v_inst_666_, 0);
v_modifyCommRingState_668_ = lean_ctor_get(v_inst_666_, 1);
v_isSharedCheck_677_ = !lean_is_exclusive(v_inst_666_);
if (v_isSharedCheck_677_ == 0)
{
v___x_670_ = v_inst_666_;
v_isShared_671_ = v_isSharedCheck_677_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_modifyCommRingState_668_);
lean_inc(v_getCommRingState_667_);
lean_dec(v_inst_666_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_677_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___f_672_; lean_object* v___x_673_; lean_object* v___x_675_; 
lean_inc(v_inst_665_);
v___f_672_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_672_, 0, v_modifyCommRingState_668_);
lean_closure_set(v___f_672_, 1, v_inst_665_);
v___x_673_ = lean_apply_2(v_inst_665_, lean_box(0), v_getCommRingState_667_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 1, v___f_672_);
lean_ctor_set(v___x_670_, 0, v___x_673_);
v___x_675_ = v___x_670_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_673_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v___f_672_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift(lean_object* v_m_678_, lean_object* v_n_679_, lean_object* v_inst_680_, lean_object* v_inst_681_){
_start:
{
lean_object* v_getCommRingState_682_; lean_object* v_modifyCommRingState_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_692_; 
v_getCommRingState_682_ = lean_ctor_get(v_inst_681_, 0);
v_modifyCommRingState_683_ = lean_ctor_get(v_inst_681_, 1);
v_isSharedCheck_692_ = !lean_is_exclusive(v_inst_681_);
if (v_isSharedCheck_692_ == 0)
{
v___x_685_ = v_inst_681_;
v_isShared_686_ = v_isSharedCheck_692_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_modifyCommRingState_683_);
lean_inc(v_getCommRingState_682_);
lean_dec(v_inst_681_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_692_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___f_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
lean_inc(v_inst_680_);
v___f_687_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_687_, 0, v_modifyCommRingState_683_);
lean_closure_set(v___f_687_, 1, v_inst_680_);
v___x_688_ = lean_apply_2(v_inst_680_, lean_box(0), v_getCommRingState_682_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 1, v___f_687_);
lean_ctor_set(v___x_685_, 0, v___x_688_);
v___x_690_ = v___x_685_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___f_687_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__0(lean_object* v_f_693_, lean_object* v_s_694_){
_start:
{
lean_object* v_toRingState_695_; lean_object* v_denoteEntries_696_; lean_object* v_nextId_697_; lean_object* v_steps_698_; lean_object* v_queue_699_; lean_object* v_basis_700_; lean_object* v_diseqs_701_; uint8_t v_recheck_702_; lean_object* v_invSet_703_; lean_object* v_powIdentityVarCount_704_; lean_object* v_numEq0_x3f_705_; uint8_t v_numEq0Updated_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_714_; 
v_toRingState_695_ = lean_ctor_get(v_s_694_, 0);
v_denoteEntries_696_ = lean_ctor_get(v_s_694_, 1);
v_nextId_697_ = lean_ctor_get(v_s_694_, 2);
v_steps_698_ = lean_ctor_get(v_s_694_, 3);
v_queue_699_ = lean_ctor_get(v_s_694_, 4);
v_basis_700_ = lean_ctor_get(v_s_694_, 5);
v_diseqs_701_ = lean_ctor_get(v_s_694_, 6);
v_recheck_702_ = lean_ctor_get_uint8(v_s_694_, sizeof(void*)*10);
v_invSet_703_ = lean_ctor_get(v_s_694_, 7);
v_powIdentityVarCount_704_ = lean_ctor_get(v_s_694_, 8);
v_numEq0_x3f_705_ = lean_ctor_get(v_s_694_, 9);
v_numEq0Updated_706_ = lean_ctor_get_uint8(v_s_694_, sizeof(void*)*10 + 1);
v_isSharedCheck_714_ = !lean_is_exclusive(v_s_694_);
if (v_isSharedCheck_714_ == 0)
{
v___x_708_ = v_s_694_;
v_isShared_709_ = v_isSharedCheck_714_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_numEq0_x3f_705_);
lean_inc(v_powIdentityVarCount_704_);
lean_inc(v_invSet_703_);
lean_inc(v_diseqs_701_);
lean_inc(v_basis_700_);
lean_inc(v_queue_699_);
lean_inc(v_steps_698_);
lean_inc(v_nextId_697_);
lean_inc(v_denoteEntries_696_);
lean_inc(v_toRingState_695_);
lean_dec(v_s_694_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_714_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_710_; lean_object* v___x_712_; 
v___x_710_ = lean_apply_1(v_f_693_, v_toRingState_695_);
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 0, v___x_710_);
v___x_712_ = v___x_708_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v___x_710_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v_denoteEntries_696_);
lean_ctor_set(v_reuseFailAlloc_713_, 2, v_nextId_697_);
lean_ctor_set(v_reuseFailAlloc_713_, 3, v_steps_698_);
lean_ctor_set(v_reuseFailAlloc_713_, 4, v_queue_699_);
lean_ctor_set(v_reuseFailAlloc_713_, 5, v_basis_700_);
lean_ctor_set(v_reuseFailAlloc_713_, 6, v_diseqs_701_);
lean_ctor_set(v_reuseFailAlloc_713_, 7, v_invSet_703_);
lean_ctor_set(v_reuseFailAlloc_713_, 8, v_powIdentityVarCount_704_);
lean_ctor_set(v_reuseFailAlloc_713_, 9, v_numEq0_x3f_705_);
lean_ctor_set_uint8(v_reuseFailAlloc_713_, sizeof(void*)*10, v_recheck_702_);
lean_ctor_set_uint8(v_reuseFailAlloc_713_, sizeof(void*)*10 + 1, v_numEq0Updated_706_);
v___x_712_ = v_reuseFailAlloc_713_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
return v___x_712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1(lean_object* v_modifyCommRingState_715_, lean_object* v_f_716_){
_start:
{
lean_object* v___f_717_; lean_object* v___x_718_; 
v___f_717_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__0), 2, 1);
lean_closure_set(v___f_717_, 0, v_f_716_);
v___x_718_ = lean_apply_1(v_modifyCommRingState_715_, v___f_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2(lean_object* v_toPure_719_, lean_object* v_____do__lift_720_){
_start:
{
lean_object* v_toRingState_721_; lean_object* v___x_722_; 
v_toRingState_721_ = lean_ctor_get(v_____do__lift_720_, 0);
lean_inc_ref(v_toRingState_721_);
lean_dec_ref(v_____do__lift_720_);
v___x_722_ = lean_apply_2(v_toPure_719_, lean_box(0), v_toRingState_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg(lean_object* v_inst_723_, lean_object* v_inst_724_){
_start:
{
lean_object* v_toApplicative_725_; lean_object* v_toBind_726_; lean_object* v_getCommRingState_727_; lean_object* v_modifyCommRingState_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_739_; 
v_toApplicative_725_ = lean_ctor_get(v_inst_723_, 0);
lean_inc_ref(v_toApplicative_725_);
v_toBind_726_ = lean_ctor_get(v_inst_723_, 1);
lean_inc(v_toBind_726_);
lean_dec_ref(v_inst_723_);
v_getCommRingState_727_ = lean_ctor_get(v_inst_724_, 0);
v_modifyCommRingState_728_ = lean_ctor_get(v_inst_724_, 1);
v_isSharedCheck_739_ = !lean_is_exclusive(v_inst_724_);
if (v_isSharedCheck_739_ == 0)
{
v___x_730_ = v_inst_724_;
v_isShared_731_ = v_isSharedCheck_739_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_modifyCommRingState_728_);
lean_inc(v_getCommRingState_727_);
lean_dec(v_inst_724_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_739_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v_toPure_732_; lean_object* v___f_733_; lean_object* v___f_734_; lean_object* v___x_735_; lean_object* v___x_737_; 
v_toPure_732_ = lean_ctor_get(v_toApplicative_725_, 1);
lean_inc(v_toPure_732_);
lean_dec_ref(v_toApplicative_725_);
v___f_733_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1), 2, 1);
lean_closure_set(v___f_733_, 0, v_modifyCommRingState_728_);
v___f_734_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2), 2, 1);
lean_closure_set(v___f_734_, 0, v_toPure_732_);
v___x_735_ = lean_apply_4(v_toBind_726_, lean_box(0), lean_box(0), v_getCommRingState_727_, v___f_734_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___f_733_);
lean_ctor_set(v___x_730_, 0, v___x_735_);
v___x_737_ = v___x_730_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v___x_735_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v___f_733_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
return v___x_737_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState(lean_object* v_m_740_, lean_object* v_inst_741_, lean_object* v_inst_742_){
_start:
{
lean_object* v_toApplicative_743_; lean_object* v_toBind_744_; lean_object* v_getCommRingState_745_; lean_object* v_modifyCommRingState_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_757_; 
v_toApplicative_743_ = lean_ctor_get(v_inst_741_, 0);
lean_inc_ref(v_toApplicative_743_);
v_toBind_744_ = lean_ctor_get(v_inst_741_, 1);
lean_inc(v_toBind_744_);
lean_dec_ref(v_inst_741_);
v_getCommRingState_745_ = lean_ctor_get(v_inst_742_, 0);
v_modifyCommRingState_746_ = lean_ctor_get(v_inst_742_, 1);
v_isSharedCheck_757_ = !lean_is_exclusive(v_inst_742_);
if (v_isSharedCheck_757_ == 0)
{
v___x_748_ = v_inst_742_;
v_isShared_749_ = v_isSharedCheck_757_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_modifyCommRingState_746_);
lean_inc(v_getCommRingState_745_);
lean_dec(v_inst_742_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_757_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v_toPure_750_; lean_object* v___f_751_; lean_object* v___f_752_; lean_object* v___x_753_; lean_object* v___x_755_; 
v_toPure_750_ = lean_ctor_get(v_toApplicative_743_, 1);
lean_inc(v_toPure_750_);
lean_dec_ref(v_toApplicative_743_);
v___f_751_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__1), 2, 1);
lean_closure_set(v___f_751_, 0, v_modifyCommRingState_746_);
v___f_752_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadRingStateOfMonadOfMonadCommRingState___redArg___lam__2), 2, 1);
lean_closure_set(v___f_752_, 0, v_toPure_750_);
v___x_753_ = lean_apply_4(v_toBind_744_, lean_box(0), lean_box(0), v_getCommRingState_745_, v___f_752_);
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 1, v___f_751_);
lean_ctor_set(v___x_748_, 0, v___x_753_);
v___x_755_ = v___x_748_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_753_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___f_751_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift___redArg___lam__0(lean_object* v_modifySemiringState_758_, lean_object* v_inst_759_, lean_object* v_f_760_){
_start:
{
lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_761_ = lean_apply_1(v_modifySemiringState_758_, v_f_760_);
v___x_762_ = lean_apply_2(v_inst_759_, lean_box(0), v___x_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift___redArg(lean_object* v_inst_763_, lean_object* v_inst_764_){
_start:
{
lean_object* v_getSemiringState_765_; lean_object* v_modifySemiringState_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_775_; 
v_getSemiringState_765_ = lean_ctor_get(v_inst_764_, 0);
v_modifySemiringState_766_ = lean_ctor_get(v_inst_764_, 1);
v_isSharedCheck_775_ = !lean_is_exclusive(v_inst_764_);
if (v_isSharedCheck_775_ == 0)
{
v___x_768_ = v_inst_764_;
v_isShared_769_ = v_isSharedCheck_775_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_modifySemiringState_766_);
lean_inc(v_getSemiringState_765_);
lean_dec(v_inst_764_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_775_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___f_770_; lean_object* v___x_771_; lean_object* v___x_773_; 
lean_inc(v_inst_763_);
v___f_770_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_770_, 0, v_modifySemiringState_766_);
lean_closure_set(v___f_770_, 1, v_inst_763_);
v___x_771_ = lean_apply_2(v_inst_763_, lean_box(0), v_getSemiringState_765_);
if (v_isShared_769_ == 0)
{
lean_ctor_set(v___x_768_, 1, v___f_770_);
lean_ctor_set(v___x_768_, 0, v___x_771_);
v___x_773_ = v___x_768_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v___f_770_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift(lean_object* v_m_776_, lean_object* v_n_777_, lean_object* v_inst_778_, lean_object* v_inst_779_){
_start:
{
lean_object* v_getSemiringState_780_; lean_object* v_modifySemiringState_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_790_; 
v_getSemiringState_780_ = lean_ctor_get(v_inst_779_, 0);
v_modifySemiringState_781_ = lean_ctor_get(v_inst_779_, 1);
v_isSharedCheck_790_ = !lean_is_exclusive(v_inst_779_);
if (v_isSharedCheck_790_ == 0)
{
v___x_783_ = v_inst_779_;
v_isShared_784_ = v_isSharedCheck_790_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_modifySemiringState_781_);
lean_inc(v_getSemiringState_780_);
lean_dec(v_inst_779_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_790_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___f_785_; lean_object* v___x_786_; lean_object* v___x_788_; 
lean_inc(v_inst_778_);
v___f_785_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_785_, 0, v_modifySemiringState_781_);
lean_closure_set(v___f_785_, 1, v_inst_778_);
v___x_786_ = lean_apply_2(v_inst_778_, lean_box(0), v_getSemiringState_780_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 1, v___f_785_);
lean_ctor_set(v___x_783_, 0, v___x_786_);
v___x_788_ = v___x_783_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v___f_785_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
}
lean_object* runtime_initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstrProof);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedEqCnstr);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState_default);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedRingState);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState_default);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedCommRingState);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState_default);
l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState = _init_l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instInhabitedState);
res = l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_0__Lean_Meta_Grind_Arith_CommRing_initFn_00___x40_Lean_Meta_Tactic_Grind_Arith_CommRing_Types_2273073757____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Grind_Arith_CommRing_ringExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_ringExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Poly(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Poly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Types(builtin);
}
#ifdef __cplusplus
}
#endif
