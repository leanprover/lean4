// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.OrHull
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Init.Data.Int.OfNat import Std.Data.TreeMap.Basic import Std.Data.TreeSet.Basic import Lean.Meta.Tactic.Grind.Formula import Lean.Util.MonadCache import Lean.Meta.NatInstTesters import Lean.Meta.IntInstTesters import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util import Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat import Lean.Meta.Tactic.Grind.Arith.Cutsat.Norm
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
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t l_Lean_Bool_toLBool(uint8_t);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_instInhabitedAdmission;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstLEInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstLENat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Expr_norm(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_addConst(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_inter___at___00Std_DTreeMap_inter_spec__0___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t l_Lean_instBEqLBool_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_Grind_Formula_Summary_find_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__2_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__3_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ToInt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "of_le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__2_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__3_value),LEAN_SCALAR_PTR_LITERAL(105, 164, 65, 191, 194, 192, 188, 236)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "of_eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__2_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 9, 233, 146, 238, 75, 109, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___boxed(lean_object**);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed, .m_arity = 15, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___boxed(lean_object**);
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__1);
v___x_5_ = lean_box(1);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
return v___x_7_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default;
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(lean_object* v_k_9_, lean_object* v_v_10_, lean_object* v_t_11_){
_start:
{
if (!lean_is_scalar(v_t_11_))
{
lean_object* v_size_12_; lean_object* v_k_13_; lean_object* v_v_14_; lean_object* v_l_15_; lean_object* v_r_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_279_; 
v_size_12_ = lean_ctor_get(v_t_11_, 0);
v_k_13_ = lean_ctor_get(v_t_11_, 1);
v_v_14_ = lean_ctor_get(v_t_11_, 2);
v_l_15_ = lean_ctor_get(v_t_11_, 3);
v_r_16_ = lean_ctor_get(v_t_11_, 4);
v_isSharedCheck_279_ = !lean_is_exclusive(v_t_11_);
if (v_isSharedCheck_279_ == 0)
{
v___x_18_ = v_t_11_;
v_isShared_19_ = v_isSharedCheck_279_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_r_16_);
lean_inc(v_l_15_);
lean_inc(v_v_14_);
lean_inc(v_k_13_);
lean_inc(v_size_12_);
lean_dec(v_t_11_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_279_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
uint8_t v___x_20_; 
v___x_20_ = lean_int_dec_lt(v_k_9_, v_k_13_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; 
v___x_21_ = lean_int_dec_eq(v_k_9_, v_k_13_);
if (v___x_21_ == 0)
{
lean_object* v_impl_22_; lean_object* v___x_23_; 
lean_dec(v_size_12_);
v_impl_22_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_k_9_, v_v_10_, v_r_16_);
v___x_23_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_15_))
{
lean_object* v_size_24_; lean_object* v_size_25_; lean_object* v_k_26_; lean_object* v_v_27_; lean_object* v_l_28_; lean_object* v_r_29_; lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v___x_32_; 
v_size_24_ = lean_ctor_get(v_l_15_, 0);
v_size_25_ = lean_ctor_get(v_impl_22_, 0);
v_k_26_ = lean_ctor_get(v_impl_22_, 1);
v_v_27_ = lean_ctor_get(v_impl_22_, 2);
v_l_28_ = lean_ctor_get(v_impl_22_, 3);
lean_inc(v_l_28_);
v_r_29_ = lean_ctor_get(v_impl_22_, 4);
v___x_30_ = lean_unsigned_to_nat(3u);
v___x_31_ = lean_nat_mul(v___x_30_, v_size_24_);
v___x_32_ = lean_nat_dec_lt(v___x_31_, v_size_25_);
lean_dec(v___x_31_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_36_; 
lean_dec(v_l_28_);
v___x_33_ = lean_nat_add(v___x_23_, v_size_24_);
v___x_34_ = lean_nat_add(v___x_33_, v_size_25_);
lean_dec(v___x_33_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_impl_22_);
lean_ctor_set(v___x_18_, 0, v___x_34_);
v___x_36_ = v___x_18_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v___x_34_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_37_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_37_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_37_, 4, v_impl_22_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
return v___x_36_;
}
}
else
{
lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_92_; 
lean_inc(v_r_29_);
lean_inc(v_v_27_);
lean_inc(v_k_26_);
lean_inc(v_size_25_);
v_isSharedCheck_92_ = !lean_is_exclusive(v_impl_22_);
if (v_isSharedCheck_92_ == 0)
{
lean_object* v_unused_93_; lean_object* v_unused_94_; lean_object* v_unused_95_; lean_object* v_unused_96_; lean_object* v_unused_97_; 
v_unused_93_ = lean_ctor_get(v_impl_22_, 4);
lean_dec(v_unused_93_);
v_unused_94_ = lean_ctor_get(v_impl_22_, 3);
lean_dec(v_unused_94_);
v_unused_95_ = lean_ctor_get(v_impl_22_, 2);
lean_dec(v_unused_95_);
v_unused_96_ = lean_ctor_get(v_impl_22_, 1);
lean_dec(v_unused_96_);
v_unused_97_ = lean_ctor_get(v_impl_22_, 0);
lean_dec(v_unused_97_);
v___x_39_ = v_impl_22_;
v_isShared_40_ = v_isSharedCheck_92_;
goto v_resetjp_38_;
}
else
{
lean_dec(v_impl_22_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_92_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v_size_41_; lean_object* v_k_42_; lean_object* v_v_43_; lean_object* v_l_44_; lean_object* v_r_45_; lean_object* v_size_46_; lean_object* v___x_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v_size_41_ = lean_ctor_get(v_l_28_, 0);
v_k_42_ = lean_ctor_get(v_l_28_, 1);
v_v_43_ = lean_ctor_get(v_l_28_, 2);
v_l_44_ = lean_ctor_get(v_l_28_, 3);
v_r_45_ = lean_ctor_get(v_l_28_, 4);
v_size_46_ = lean_ctor_get(v_r_29_, 0);
v___x_47_ = lean_unsigned_to_nat(2u);
v___x_48_ = lean_nat_mul(v___x_47_, v_size_46_);
v___x_49_ = lean_nat_dec_lt(v_size_41_, v___x_48_);
lean_dec(v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_77_; 
lean_inc(v_r_45_);
lean_inc(v_l_44_);
lean_inc(v_v_43_);
lean_inc(v_k_42_);
v_isSharedCheck_77_ = !lean_is_exclusive(v_l_28_);
if (v_isSharedCheck_77_ == 0)
{
lean_object* v_unused_78_; lean_object* v_unused_79_; lean_object* v_unused_80_; lean_object* v_unused_81_; lean_object* v_unused_82_; 
v_unused_78_ = lean_ctor_get(v_l_28_, 4);
lean_dec(v_unused_78_);
v_unused_79_ = lean_ctor_get(v_l_28_, 3);
lean_dec(v_unused_79_);
v_unused_80_ = lean_ctor_get(v_l_28_, 2);
lean_dec(v_unused_80_);
v_unused_81_ = lean_ctor_get(v_l_28_, 1);
lean_dec(v_unused_81_);
v_unused_82_ = lean_ctor_get(v_l_28_, 0);
lean_dec(v_unused_82_);
v___x_51_ = v_l_28_;
v_isShared_52_ = v_isSharedCheck_77_;
goto v_resetjp_50_;
}
else
{
lean_dec(v_l_28_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_77_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___y_58_; lean_object* v___y_67_; 
v___x_53_ = lean_nat_add(v___x_23_, v_size_24_);
v___x_54_ = lean_nat_add(v___x_53_, v_size_25_);
lean_dec(v_size_25_);
if (!lean_is_scalar(v_l_44_))
{
lean_object* v_size_75_; 
v_size_75_ = lean_ctor_get(v_l_44_, 0);
lean_inc(v_size_75_);
v___y_67_ = v_size_75_;
goto v___jp_66_;
}
else
{
lean_object* v___x_76_; 
v___x_76_ = lean_unsigned_to_nat(0u);
v___y_67_ = v___x_76_;
goto v___jp_66_;
}
v___jp_55_:
{
lean_object* v___x_59_; lean_object* v___x_61_; 
v___x_59_ = lean_nat_add(v___y_56_, v___y_58_);
lean_dec(v___y_58_);
lean_dec(v___y_56_);
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 4, v_r_29_);
lean_ctor_set(v___x_51_, 3, v_r_45_);
lean_ctor_set(v___x_51_, 2, v_v_27_);
lean_ctor_set(v___x_51_, 1, v_k_26_);
lean_ctor_set(v___x_51_, 0, v___x_59_);
v___x_61_ = v___x_51_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v___x_59_);
lean_ctor_set(v_reuseFailAlloc_65_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_65_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_65_, 3, v_r_45_);
lean_ctor_set(v_reuseFailAlloc_65_, 4, v_r_29_);
v___x_61_ = v_reuseFailAlloc_65_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
lean_object* v___x_63_; 
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 4, v___x_61_);
lean_ctor_set(v___x_39_, 3, v___y_57_);
lean_ctor_set(v___x_39_, 2, v_v_43_);
lean_ctor_set(v___x_39_, 1, v_k_42_);
lean_ctor_set(v___x_39_, 0, v___x_54_);
v___x_63_ = v___x_39_;
goto v_reusejp_62_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v___x_54_);
lean_ctor_set(v_reuseFailAlloc_64_, 1, v_k_42_);
lean_ctor_set(v_reuseFailAlloc_64_, 2, v_v_43_);
lean_ctor_set(v_reuseFailAlloc_64_, 3, v___y_57_);
lean_ctor_set(v_reuseFailAlloc_64_, 4, v___x_61_);
v___x_63_ = v_reuseFailAlloc_64_;
goto v_reusejp_62_;
}
v_reusejp_62_:
{
return v___x_63_;
}
}
}
v___jp_66_:
{
lean_object* v___x_68_; lean_object* v___x_70_; 
v___x_68_ = lean_nat_add(v___x_53_, v___y_67_);
lean_dec(v___y_67_);
lean_dec(v___x_53_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_l_44_);
lean_ctor_set(v___x_18_, 0, v___x_68_);
v___x_70_ = v___x_18_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v___x_68_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_74_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_74_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_74_, 4, v_l_44_);
v___x_70_ = v_reuseFailAlloc_74_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
lean_object* v___x_71_; 
v___x_71_ = lean_nat_add(v___x_23_, v_size_46_);
if (!lean_is_scalar(v_r_45_))
{
lean_object* v_size_72_; 
v_size_72_ = lean_ctor_get(v_r_45_, 0);
lean_inc(v_size_72_);
v___y_56_ = v___x_71_;
v___y_57_ = v___x_70_;
v___y_58_ = v_size_72_;
goto v___jp_55_;
}
else
{
lean_object* v___x_73_; 
v___x_73_ = lean_unsigned_to_nat(0u);
v___y_56_ = v___x_71_;
v___y_57_ = v___x_70_;
v___y_58_ = v___x_73_;
goto v___jp_55_;
}
}
}
}
}
else
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_87_; 
v___x_83_ = lean_nat_add(v___x_23_, v_size_24_);
v___x_84_ = lean_nat_add(v___x_83_, v_size_25_);
lean_dec(v_size_25_);
v___x_85_ = lean_nat_add(v___x_83_, v_size_41_);
lean_dec(v___x_83_);
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 4, v_l_28_);
lean_ctor_set(v___x_39_, 3, v_l_15_);
lean_ctor_set(v___x_39_, 2, v_v_14_);
lean_ctor_set(v___x_39_, 1, v_k_13_);
lean_ctor_set(v___x_39_, 0, v___x_85_);
v___x_87_ = v___x_39_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_85_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_91_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_91_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_91_, 4, v_l_28_);
v___x_87_ = v_reuseFailAlloc_91_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
lean_object* v___x_89_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_29_);
lean_ctor_set(v___x_18_, 3, v___x_87_);
lean_ctor_set(v___x_18_, 2, v_v_27_);
lean_ctor_set(v___x_18_, 1, v_k_26_);
lean_ctor_set(v___x_18_, 0, v___x_84_);
v___x_89_ = v___x_18_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_90_; 
v_reuseFailAlloc_90_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_90_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_90_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_90_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_90_, 3, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_90_, 4, v_r_29_);
v___x_89_ = v_reuseFailAlloc_90_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
return v___x_89_;
}
}
}
}
}
}
else
{
lean_object* v_l_98_; 
v_l_98_ = lean_ctor_get(v_impl_22_, 3);
lean_inc(v_l_98_);
if (!lean_is_scalar(v_l_98_))
{
lean_object* v_r_99_; lean_object* v_k_100_; lean_object* v_v_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_124_; 
v_r_99_ = lean_ctor_get(v_impl_22_, 4);
v_k_100_ = lean_ctor_get(v_impl_22_, 1);
v_v_101_ = lean_ctor_get(v_impl_22_, 2);
v_isSharedCheck_124_ = !lean_is_exclusive(v_impl_22_);
if (v_isSharedCheck_124_ == 0)
{
lean_object* v_unused_125_; lean_object* v_unused_126_; 
v_unused_125_ = lean_ctor_get(v_impl_22_, 3);
lean_dec(v_unused_125_);
v_unused_126_ = lean_ctor_get(v_impl_22_, 0);
lean_dec(v_unused_126_);
v___x_103_ = v_impl_22_;
v_isShared_104_ = v_isSharedCheck_124_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_r_99_);
lean_inc(v_v_101_);
lean_inc(v_k_100_);
lean_dec(v_impl_22_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_124_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v_k_105_; lean_object* v_v_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_120_; 
v_k_105_ = lean_ctor_get(v_l_98_, 1);
v_v_106_ = lean_ctor_get(v_l_98_, 2);
v_isSharedCheck_120_ = !lean_is_exclusive(v_l_98_);
if (v_isSharedCheck_120_ == 0)
{
lean_object* v_unused_121_; lean_object* v_unused_122_; lean_object* v_unused_123_; 
v_unused_121_ = lean_ctor_get(v_l_98_, 4);
lean_dec(v_unused_121_);
v_unused_122_ = lean_ctor_get(v_l_98_, 3);
lean_dec(v_unused_122_);
v_unused_123_ = lean_ctor_get(v_l_98_, 0);
lean_dec(v_unused_123_);
v___x_108_ = v_l_98_;
v_isShared_109_ = v_isSharedCheck_120_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_v_106_);
lean_inc(v_k_105_);
lean_dec(v_l_98_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_120_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_110_; lean_object* v___x_112_; 
v___x_110_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_99_, 2);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 4, v_r_99_);
lean_ctor_set(v___x_108_, 3, v_r_99_);
lean_ctor_set(v___x_108_, 2, v_v_14_);
lean_ctor_set(v___x_108_, 1, v_k_13_);
lean_ctor_set(v___x_108_, 0, v___x_23_);
v___x_112_ = v___x_108_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v_r_99_);
lean_ctor_set(v_reuseFailAlloc_119_, 4, v_r_99_);
v___x_112_ = v_reuseFailAlloc_119_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
lean_object* v___x_114_; 
lean_inc(v_r_99_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 3, v_r_99_);
lean_ctor_set(v___x_103_, 0, v___x_23_);
v___x_114_ = v___x_103_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v_k_100_);
lean_ctor_set(v_reuseFailAlloc_118_, 2, v_v_101_);
lean_ctor_set(v_reuseFailAlloc_118_, 3, v_r_99_);
lean_ctor_set(v_reuseFailAlloc_118_, 4, v_r_99_);
v___x_114_ = v_reuseFailAlloc_118_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_116_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_114_);
lean_ctor_set(v___x_18_, 3, v___x_112_);
lean_ctor_set(v___x_18_, 2, v_v_106_);
lean_ctor_set(v___x_18_, 1, v_k_105_);
lean_ctor_set(v___x_18_, 0, v___x_110_);
v___x_116_ = v___x_18_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v___x_110_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v_k_105_);
lean_ctor_set(v_reuseFailAlloc_117_, 2, v_v_106_);
lean_ctor_set(v_reuseFailAlloc_117_, 3, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_117_, 4, v___x_114_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
}
}
}
}
else
{
lean_object* v_r_127_; 
v_r_127_ = lean_ctor_get(v_impl_22_, 4);
lean_inc(v_r_127_);
if (!lean_is_scalar(v_r_127_))
{
lean_object* v_k_128_; lean_object* v_v_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_140_; 
v_k_128_ = lean_ctor_get(v_impl_22_, 1);
v_v_129_ = lean_ctor_get(v_impl_22_, 2);
v_isSharedCheck_140_ = !lean_is_exclusive(v_impl_22_);
if (v_isSharedCheck_140_ == 0)
{
lean_object* v_unused_141_; lean_object* v_unused_142_; lean_object* v_unused_143_; 
v_unused_141_ = lean_ctor_get(v_impl_22_, 4);
lean_dec(v_unused_141_);
v_unused_142_ = lean_ctor_get(v_impl_22_, 3);
lean_dec(v_unused_142_);
v_unused_143_ = lean_ctor_get(v_impl_22_, 0);
lean_dec(v_unused_143_);
v___x_131_ = v_impl_22_;
v_isShared_132_ = v_isSharedCheck_140_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_v_129_);
lean_inc(v_k_128_);
lean_dec(v_impl_22_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_140_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; lean_object* v___x_135_; 
v___x_133_ = lean_unsigned_to_nat(3u);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 4, v_l_98_);
lean_ctor_set(v___x_131_, 2, v_v_14_);
lean_ctor_set(v___x_131_, 1, v_k_13_);
lean_ctor_set(v___x_131_, 0, v___x_23_);
v___x_135_ = v___x_131_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_139_, 3, v_l_98_);
lean_ctor_set(v_reuseFailAlloc_139_, 4, v_l_98_);
v___x_135_ = v_reuseFailAlloc_139_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
lean_object* v___x_137_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_127_);
lean_ctor_set(v___x_18_, 3, v___x_135_);
lean_ctor_set(v___x_18_, 2, v_v_129_);
lean_ctor_set(v___x_18_, 1, v_k_128_);
lean_ctor_set(v___x_18_, 0, v___x_133_);
v___x_137_ = v___x_18_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v___x_133_);
lean_ctor_set(v_reuseFailAlloc_138_, 1, v_k_128_);
lean_ctor_set(v_reuseFailAlloc_138_, 2, v_v_129_);
lean_ctor_set(v_reuseFailAlloc_138_, 3, v___x_135_);
lean_ctor_set(v_reuseFailAlloc_138_, 4, v_r_127_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
}
}
else
{
lean_object* v___x_144_; lean_object* v___x_146_; 
v___x_144_ = lean_unsigned_to_nat(2u);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_impl_22_);
lean_ctor_set(v___x_18_, 3, v_r_127_);
lean_ctor_set(v___x_18_, 0, v___x_144_);
v___x_146_ = v___x_18_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_147_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_147_, 3, v_r_127_);
lean_ctor_set(v_reuseFailAlloc_147_, 4, v_impl_22_);
v___x_146_ = v_reuseFailAlloc_147_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
return v___x_146_;
}
}
}
}
}
else
{
lean_object* v___x_149_; 
lean_dec(v_v_14_);
lean_dec(v_k_13_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 2, v_v_10_);
lean_ctor_set(v___x_18_, 1, v_k_9_);
v___x_149_ = v___x_18_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v_size_12_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_k_9_);
lean_ctor_set(v_reuseFailAlloc_150_, 2, v_v_10_);
lean_ctor_set(v_reuseFailAlloc_150_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_150_, 4, v_r_16_);
v___x_149_ = v_reuseFailAlloc_150_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
return v___x_149_;
}
}
}
else
{
lean_object* v_impl_151_; lean_object* v___x_152_; 
lean_dec(v_size_12_);
v_impl_151_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_k_9_, v_v_10_, v_l_15_);
v___x_152_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_16_))
{
lean_object* v_size_153_; lean_object* v_size_154_; lean_object* v_k_155_; lean_object* v_v_156_; lean_object* v_l_157_; lean_object* v_r_158_; lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v_size_153_ = lean_ctor_get(v_r_16_, 0);
v_size_154_ = lean_ctor_get(v_impl_151_, 0);
v_k_155_ = lean_ctor_get(v_impl_151_, 1);
v_v_156_ = lean_ctor_get(v_impl_151_, 2);
v_l_157_ = lean_ctor_get(v_impl_151_, 3);
v_r_158_ = lean_ctor_get(v_impl_151_, 4);
lean_inc(v_r_158_);
v___x_159_ = lean_unsigned_to_nat(3u);
v___x_160_ = lean_nat_mul(v___x_159_, v_size_153_);
v___x_161_ = lean_nat_dec_lt(v___x_160_, v_size_154_);
lean_dec(v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_165_; 
lean_dec(v_r_158_);
v___x_162_ = lean_nat_add(v___x_152_, v_size_154_);
v___x_163_ = lean_nat_add(v___x_162_, v_size_153_);
lean_dec(v___x_162_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 3, v_impl_151_);
lean_ctor_set(v___x_18_, 0, v___x_163_);
v___x_165_ = v___x_18_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_166_, 3, v_impl_151_);
lean_ctor_set(v_reuseFailAlloc_166_, 4, v_r_16_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
else
{
lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_223_; 
lean_inc(v_l_157_);
lean_inc(v_v_156_);
lean_inc(v_k_155_);
lean_inc(v_size_154_);
v_isSharedCheck_223_ = !lean_is_exclusive(v_impl_151_);
if (v_isSharedCheck_223_ == 0)
{
lean_object* v_unused_224_; lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_224_ = lean_ctor_get(v_impl_151_, 4);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_impl_151_, 3);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_impl_151_, 2);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_impl_151_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_impl_151_, 0);
lean_dec(v_unused_228_);
v___x_168_ = v_impl_151_;
v_isShared_169_ = v_isSharedCheck_223_;
goto v_resetjp_167_;
}
else
{
lean_dec(v_impl_151_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_223_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v_size_170_; lean_object* v_size_171_; lean_object* v_k_172_; lean_object* v_v_173_; lean_object* v_l_174_; lean_object* v_r_175_; lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; 
v_size_170_ = lean_ctor_get(v_l_157_, 0);
v_size_171_ = lean_ctor_get(v_r_158_, 0);
v_k_172_ = lean_ctor_get(v_r_158_, 1);
v_v_173_ = lean_ctor_get(v_r_158_, 2);
v_l_174_ = lean_ctor_get(v_r_158_, 3);
v_r_175_ = lean_ctor_get(v_r_158_, 4);
v___x_176_ = lean_unsigned_to_nat(2u);
v___x_177_ = lean_nat_mul(v___x_176_, v_size_170_);
v___x_178_ = lean_nat_dec_lt(v_size_171_, v___x_177_);
lean_dec(v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_207_; 
lean_inc(v_r_175_);
lean_inc(v_l_174_);
lean_inc(v_v_173_);
lean_inc(v_k_172_);
v_isSharedCheck_207_ = !lean_is_exclusive(v_r_158_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; lean_object* v_unused_211_; lean_object* v_unused_212_; 
v_unused_208_ = lean_ctor_get(v_r_158_, 4);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_r_158_, 3);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_r_158_, 2);
lean_dec(v_unused_210_);
v_unused_211_ = lean_ctor_get(v_r_158_, 1);
lean_dec(v_unused_211_);
v_unused_212_ = lean_ctor_get(v_r_158_, 0);
lean_dec(v_unused_212_);
v___x_180_ = v_r_158_;
v_isShared_181_ = v_isSharedCheck_207_;
goto v_resetjp_179_;
}
else
{
lean_dec(v_r_158_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_207_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___y_185_; lean_object* v___y_186_; lean_object* v___y_187_; lean_object* v___x_195_; lean_object* v___y_197_; 
v___x_182_ = lean_nat_add(v___x_152_, v_size_154_);
lean_dec(v_size_154_);
v___x_183_ = lean_nat_add(v___x_182_, v_size_153_);
lean_dec(v___x_182_);
v___x_195_ = lean_nat_add(v___x_152_, v_size_170_);
if (!lean_is_scalar(v_l_174_))
{
lean_object* v_size_205_; 
v_size_205_ = lean_ctor_get(v_l_174_, 0);
lean_inc(v_size_205_);
v___y_197_ = v_size_205_;
goto v___jp_196_;
}
else
{
lean_object* v___x_206_; 
v___x_206_ = lean_unsigned_to_nat(0u);
v___y_197_ = v___x_206_;
goto v___jp_196_;
}
v___jp_184_:
{
lean_object* v___x_188_; lean_object* v___x_190_; 
v___x_188_ = lean_nat_add(v___y_185_, v___y_187_);
lean_dec(v___y_187_);
lean_dec(v___y_185_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 4, v_r_16_);
lean_ctor_set(v___x_180_, 3, v_r_175_);
lean_ctor_set(v___x_180_, 2, v_v_14_);
lean_ctor_set(v___x_180_, 1, v_k_13_);
lean_ctor_set(v___x_180_, 0, v___x_188_);
v___x_190_ = v___x_180_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v_r_175_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v_r_16_);
v___x_190_ = v_reuseFailAlloc_194_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_192_; 
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 4, v___x_190_);
lean_ctor_set(v___x_168_, 3, v___y_186_);
lean_ctor_set(v___x_168_, 2, v_v_173_);
lean_ctor_set(v___x_168_, 1, v_k_172_);
lean_ctor_set(v___x_168_, 0, v___x_183_);
v___x_192_ = v___x_168_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_k_172_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_v_173_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v___y_186_);
lean_ctor_set(v_reuseFailAlloc_193_, 4, v___x_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
v___jp_196_:
{
lean_object* v___x_198_; lean_object* v___x_200_; 
v___x_198_ = lean_nat_add(v___x_195_, v___y_197_);
lean_dec(v___y_197_);
lean_dec(v___x_195_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_l_174_);
lean_ctor_set(v___x_18_, 3, v_l_157_);
lean_ctor_set(v___x_18_, 2, v_v_156_);
lean_ctor_set(v___x_18_, 1, v_k_155_);
lean_ctor_set(v___x_18_, 0, v___x_198_);
v___x_200_ = v___x_18_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_k_155_);
lean_ctor_set(v_reuseFailAlloc_204_, 2, v_v_156_);
lean_ctor_set(v_reuseFailAlloc_204_, 3, v_l_157_);
lean_ctor_set(v_reuseFailAlloc_204_, 4, v_l_174_);
v___x_200_ = v_reuseFailAlloc_204_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_201_; 
v___x_201_ = lean_nat_add(v___x_152_, v_size_153_);
if (!lean_is_scalar(v_r_175_))
{
lean_object* v_size_202_; 
v_size_202_ = lean_ctor_get(v_r_175_, 0);
lean_inc(v_size_202_);
v___y_185_ = v___x_201_;
v___y_186_ = v___x_200_;
v___y_187_ = v_size_202_;
goto v___jp_184_;
}
else
{
lean_object* v___x_203_; 
v___x_203_ = lean_unsigned_to_nat(0u);
v___y_185_ = v___x_201_;
v___y_186_ = v___x_200_;
v___y_187_ = v___x_203_;
goto v___jp_184_;
}
}
}
}
}
else
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_218_; 
v___x_213_ = lean_nat_add(v___x_152_, v_size_154_);
lean_dec(v_size_154_);
v___x_214_ = lean_nat_add(v___x_213_, v_size_153_);
lean_dec(v___x_213_);
v___x_215_ = lean_nat_add(v___x_152_, v_size_153_);
v___x_216_ = lean_nat_add(v___x_215_, v_size_171_);
lean_dec(v___x_215_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 4, v_r_16_);
lean_ctor_set(v___x_168_, 3, v_r_158_);
lean_ctor_set(v___x_168_, 2, v_v_14_);
lean_ctor_set(v___x_168_, 1, v_k_13_);
lean_ctor_set(v___x_168_, 0, v___x_216_);
v___x_218_ = v___x_168_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_222_, 3, v_r_158_);
lean_ctor_set(v_reuseFailAlloc_222_, 4, v_r_16_);
v___x_218_ = v_reuseFailAlloc_222_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_220_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_218_);
lean_ctor_set(v___x_18_, 3, v_l_157_);
lean_ctor_set(v___x_18_, 2, v_v_156_);
lean_ctor_set(v___x_18_, 1, v_k_155_);
lean_ctor_set(v___x_18_, 0, v___x_214_);
v___x_220_ = v___x_18_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_k_155_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_v_156_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v_l_157_);
lean_ctor_set(v_reuseFailAlloc_221_, 4, v___x_218_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
}
}
}
}
else
{
lean_object* v_l_229_; 
v_l_229_ = lean_ctor_get(v_impl_151_, 3);
if (!lean_is_scalar(v_l_229_))
{
lean_object* v_r_230_; lean_object* v_k_231_; lean_object* v_v_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_243_; 
lean_inc_ref(v_l_229_);
v_r_230_ = lean_ctor_get(v_impl_151_, 4);
v_k_231_ = lean_ctor_get(v_impl_151_, 1);
v_v_232_ = lean_ctor_get(v_impl_151_, 2);
v_isSharedCheck_243_ = !lean_is_exclusive(v_impl_151_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; lean_object* v_unused_245_; 
v_unused_244_ = lean_ctor_get(v_impl_151_, 3);
lean_dec(v_unused_244_);
v_unused_245_ = lean_ctor_get(v_impl_151_, 0);
lean_dec(v_unused_245_);
v___x_234_ = v_impl_151_;
v_isShared_235_ = v_isSharedCheck_243_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_r_230_);
lean_inc(v_v_232_);
lean_inc(v_k_231_);
lean_dec(v_impl_151_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_243_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_230_);
if (v_isShared_235_ == 0)
{
lean_ctor_set(v___x_234_, 3, v_r_230_);
lean_ctor_set(v___x_234_, 2, v_v_14_);
lean_ctor_set(v___x_234_, 1, v_k_13_);
lean_ctor_set(v___x_234_, 0, v___x_152_);
v___x_238_ = v___x_234_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v_r_230_);
lean_ctor_set(v_reuseFailAlloc_242_, 4, v_r_230_);
v___x_238_ = v_reuseFailAlloc_242_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_240_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_238_);
lean_ctor_set(v___x_18_, 3, v_l_229_);
lean_ctor_set(v___x_18_, 2, v_v_232_);
lean_ctor_set(v___x_18_, 1, v_k_231_);
lean_ctor_set(v___x_18_, 0, v___x_236_);
v___x_240_ = v___x_18_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_k_231_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v_v_232_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v_l_229_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v___x_238_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
}
else
{
lean_object* v_r_246_; 
v_r_246_ = lean_ctor_get(v_impl_151_, 4);
lean_inc(v_r_246_);
if (!lean_is_scalar(v_r_246_))
{
lean_object* v_k_247_; lean_object* v_v_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_271_; 
lean_inc(v_l_229_);
v_k_247_ = lean_ctor_get(v_impl_151_, 1);
v_v_248_ = lean_ctor_get(v_impl_151_, 2);
v_isSharedCheck_271_ = !lean_is_exclusive(v_impl_151_);
if (v_isSharedCheck_271_ == 0)
{
lean_object* v_unused_272_; lean_object* v_unused_273_; lean_object* v_unused_274_; 
v_unused_272_ = lean_ctor_get(v_impl_151_, 4);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_impl_151_, 3);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v_impl_151_, 0);
lean_dec(v_unused_274_);
v___x_250_ = v_impl_151_;
v_isShared_251_ = v_isSharedCheck_271_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_v_248_);
lean_inc(v_k_247_);
lean_dec(v_impl_151_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_271_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_k_252_; lean_object* v_v_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_267_; 
v_k_252_ = lean_ctor_get(v_r_246_, 1);
v_v_253_ = lean_ctor_get(v_r_246_, 2);
v_isSharedCheck_267_ = !lean_is_exclusive(v_r_246_);
if (v_isSharedCheck_267_ == 0)
{
lean_object* v_unused_268_; lean_object* v_unused_269_; lean_object* v_unused_270_; 
v_unused_268_ = lean_ctor_get(v_r_246_, 4);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_r_246_, 3);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v_r_246_, 0);
lean_dec(v_unused_270_);
v___x_255_ = v_r_246_;
v_isShared_256_ = v_isSharedCheck_267_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_v_253_);
lean_inc(v_k_252_);
lean_dec(v_r_246_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_267_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_257_ = lean_unsigned_to_nat(3u);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 4, v_l_229_);
lean_ctor_set(v___x_255_, 3, v_l_229_);
lean_ctor_set(v___x_255_, 2, v_v_248_);
lean_ctor_set(v___x_255_, 1, v_k_247_);
lean_ctor_set(v___x_255_, 0, v___x_152_);
v___x_259_ = v___x_255_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v_k_247_);
lean_ctor_set(v_reuseFailAlloc_266_, 2, v_v_248_);
lean_ctor_set(v_reuseFailAlloc_266_, 3, v_l_229_);
lean_ctor_set(v_reuseFailAlloc_266_, 4, v_l_229_);
v___x_259_ = v_reuseFailAlloc_266_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_261_; 
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 4, v_l_229_);
lean_ctor_set(v___x_250_, 2, v_v_14_);
lean_ctor_set(v___x_250_, 1, v_k_13_);
lean_ctor_set(v___x_250_, 0, v___x_152_);
v___x_261_ = v___x_250_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_l_229_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_l_229_);
v___x_261_ = v_reuseFailAlloc_265_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_263_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_261_);
lean_ctor_set(v___x_18_, 3, v___x_259_);
lean_ctor_set(v___x_18_, 2, v_v_253_);
lean_ctor_set(v___x_18_, 1, v_k_252_);
lean_ctor_set(v___x_18_, 0, v___x_257_);
v___x_263_ = v___x_18_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_k_252_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_v_253_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_264_, 4, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
}
}
else
{
lean_object* v___x_275_; lean_object* v___x_277_; 
v___x_275_ = lean_unsigned_to_nat(2u);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_246_);
lean_ctor_set(v___x_18_, 3, v_impl_151_);
lean_ctor_set(v___x_18_, 0, v___x_275_);
v___x_277_ = v___x_18_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_275_);
lean_ctor_set(v_reuseFailAlloc_278_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_278_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_278_, 3, v_impl_151_);
lean_ctor_set(v_reuseFailAlloc_278_, 4, v_r_246_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = lean_unsigned_to_nat(1u);
v___x_281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v_k_9_);
lean_ctor_set(v___x_281_, 2, v_v_10_);
lean_ctor_set(v___x_281_, 3, v_t_11_);
lean_ctor_set(v___x_281_, 4, v_t_11_);
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_x_282_, lean_object* v_x_283_, lean_object* v_x_284_, lean_object* v_x_285_){
_start:
{
lean_object* v_ks_286_; lean_object* v_vs_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_311_; 
v_ks_286_ = lean_ctor_get(v_x_282_, 0);
v_vs_287_ = lean_ctor_get(v_x_282_, 1);
v_isSharedCheck_311_ = !lean_is_exclusive(v_x_282_);
if (v_isSharedCheck_311_ == 0)
{
v___x_289_ = v_x_282_;
v_isShared_290_ = v_isSharedCheck_311_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_vs_287_);
lean_inc(v_ks_286_);
lean_dec(v_x_282_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_311_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_array_get_size(v_ks_286_);
v___x_292_ = lean_nat_dec_lt(v_x_283_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
lean_dec(v_x_283_);
v___x_293_ = lean_array_push(v_ks_286_, v_x_284_);
v___x_294_ = lean_array_push(v_vs_287_, v_x_285_);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 1, v___x_294_);
lean_ctor_set(v___x_289_, 0, v___x_293_);
v___x_296_ = v___x_289_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
else
{
lean_object* v_k_x27_298_; uint8_t v___x_299_; 
v_k_x27_298_ = lean_array_fget_borrowed(v_ks_286_, v_x_283_);
v___x_299_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_284_, v_k_x27_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_301_; 
if (v_isShared_290_ == 0)
{
v___x_301_ = v___x_289_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_ks_286_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_vs_287_);
v___x_301_ = v_reuseFailAlloc_305_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_302_ = lean_unsigned_to_nat(1u);
v___x_303_ = lean_nat_add(v_x_283_, v___x_302_);
lean_dec(v_x_283_);
v_x_282_ = v___x_301_;
v_x_283_ = v___x_303_;
goto _start;
}
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_309_; 
v___x_306_ = lean_array_fset(v_ks_286_, v_x_283_, v_x_284_);
v___x_307_ = lean_array_fset(v_vs_287_, v_x_283_, v_x_285_);
lean_dec(v_x_283_);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 1, v___x_307_);
lean_ctor_set(v___x_289_, 0, v___x_306_);
v___x_309_ = v___x_289_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v___x_307_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
return v___x_309_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(lean_object* v_n_312_, lean_object* v_k_313_, lean_object* v_v_314_){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_unsigned_to_nat(0u);
v___x_316_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(v_n_312_, v___x_315_, v_k_313_, v_v_314_);
return v___x_316_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(lean_object* v_x_318_, size_t v_x_319_, size_t v_x_320_, lean_object* v_x_321_, lean_object* v_x_322_){
_start:
{
if (lean_ptr_tag(v_x_318_) == 0)
{
lean_object* v_es_323_; size_t v___x_324_; size_t v___x_325_; lean_object* v_j_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v_es_323_ = lean_ctor_get(v_x_318_, 0);
v___x_324_ = ((size_t)31ULL);
v___x_325_ = lean_usize_land(v_x_319_, v___x_324_);
v_j_326_ = lean_usize_to_nat(v___x_325_);
v___x_327_ = lean_array_get_size(v_es_323_);
v___x_328_ = lean_nat_dec_lt(v_j_326_, v___x_327_);
if (v___x_328_ == 0)
{
lean_dec(v_j_326_);
lean_dec(v_x_322_);
lean_dec_ref(v_x_321_);
return v_x_318_;
}
else
{
lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_368_; 
lean_inc_ref(v_es_323_);
v_isSharedCheck_368_ = !lean_is_exclusive(v_x_318_);
if (v_isSharedCheck_368_ == 0)
{
lean_object* v_unused_369_; 
v_unused_369_ = lean_ctor_get(v_x_318_, 0);
lean_dec(v_unused_369_);
v___x_330_ = v_x_318_;
v_isShared_331_ = v_isSharedCheck_368_;
goto v_resetjp_329_;
}
else
{
lean_dec(v_x_318_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_368_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v_xs_332_; lean_object* v_v_333_; lean_object* v___x_334_; lean_object* v_xs_x27_335_; lean_object* v___y_337_; 
v_xs_332_ = lean_ensure_exclusive_array(v_es_323_);
v_v_333_ = lean_array_fget_borrowed(v_xs_332_, v_j_326_);
v___x_334_ = lean_box(0);
v_xs_x27_335_ = lean_array_fset_exclusive_no_dec(v_xs_332_, v_j_326_, v___x_334_);
switch(lean_obj_tag(v_v_333_))
{
case 0:
{
lean_object* v_key_342_; lean_object* v_val_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_353_; 
v_key_342_ = lean_ctor_get(v_v_333_, 0);
v_val_343_ = lean_ctor_get(v_v_333_, 1);
v_isSharedCheck_353_ = !lean_is_exclusive(v_v_333_);
if (v_isSharedCheck_353_ == 0)
{
v___x_345_ = v_v_333_;
v_isShared_346_ = v_isSharedCheck_353_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_val_343_);
lean_inc(v_key_342_);
lean_dec(v_v_333_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_353_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
uint8_t v___x_347_; 
v___x_347_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_321_, v_key_342_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; lean_object* v___x_349_; 
lean_del_object(v___x_345_);
v___x_348_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_342_, v_val_343_, v_x_321_, v_x_322_);
v___x_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_349_, 0, v___x_348_);
v___y_337_ = v___x_349_;
goto v___jp_336_;
}
else
{
lean_object* v___x_351_; 
lean_dec(v_val_343_);
lean_dec(v_key_342_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 1, v_x_322_);
lean_ctor_set(v___x_345_, 0, v_x_321_);
v___x_351_ = v___x_345_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_x_321_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_x_322_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
v___y_337_ = v___x_351_;
goto v___jp_336_;
}
}
}
}
case 1:
{
lean_object* v_node_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_366_; 
v_node_354_ = lean_ctor_get(v_v_333_, 0);
v_isSharedCheck_366_ = !lean_is_exclusive(v_v_333_);
if (v_isSharedCheck_366_ == 0)
{
v___x_356_ = v_v_333_;
v_isShared_357_ = v_isSharedCheck_366_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_node_354_);
lean_dec(v_v_333_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_366_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_358_ = ((size_t)5ULL);
v___x_359_ = lean_usize_shift_right(v_x_319_, v___x_358_);
v___x_360_ = ((size_t)1ULL);
v___x_361_ = lean_usize_add(v_x_320_, v___x_360_);
v___x_362_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_node_354_, v___x_359_, v___x_361_, v_x_321_, v_x_322_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___x_362_);
v___x_364_ = v___x_356_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_362_);
v___x_364_ = v_reuseFailAlloc_365_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
v___y_337_ = v___x_364_;
goto v___jp_336_;
}
}
}
case 2:
{
lean_object* v___x_367_; 
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v_x_321_);
lean_ctor_set(v___x_367_, 1, v_x_322_);
v___y_337_ = v___x_367_;
goto v___jp_336_;
}
default: LEAN_UNREACHABLE();
}
v___jp_336_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = lean_array_fset(v_xs_x27_335_, v_j_326_, v___y_337_);
lean_dec(v_j_326_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 0, v___x_338_);
v___x_340_ = v___x_330_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v___x_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
}
else
{
lean_object* v_ks_370_; lean_object* v_vs_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_389_; 
v_ks_370_ = lean_ctor_get(v_x_318_, 0);
v_vs_371_ = lean_ctor_get(v_x_318_, 1);
v_isSharedCheck_389_ = !lean_is_exclusive(v_x_318_);
if (v_isSharedCheck_389_ == 0)
{
v___x_373_ = v_x_318_;
v_isShared_374_ = v_isSharedCheck_389_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_vs_371_);
lean_inc(v_ks_370_);
lean_dec(v_x_318_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_389_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_376_; 
if (v_isShared_374_ == 0)
{
v___x_376_ = v___x_373_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_ks_370_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_vs_371_);
v___x_376_ = v_reuseFailAlloc_388_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
lean_object* v_newNode_377_; size_t v___x_378_; uint8_t v___x_379_; 
v_newNode_377_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(v___x_376_, v_x_321_, v_x_322_);
v___x_378_ = ((size_t)7ULL);
v___x_379_ = lean_usize_dec_le(v___x_378_, v_x_320_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_380_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_377_);
v___x_381_ = lean_unsigned_to_nat(4u);
v___x_382_ = lean_nat_dec_lt(v___x_380_, v___x_381_);
lean_dec(v___x_380_);
if (v___x_382_ == 0)
{
lean_object* v_ks_383_; lean_object* v_vs_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v_ks_383_ = lean_ctor_get(v_newNode_377_, 0);
lean_inc_ref(v_ks_383_);
v_vs_384_ = lean_ctor_get(v_newNode_377_, 1);
lean_inc_ref(v_vs_384_);
lean_dec_ref(v_newNode_377_);
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0);
v___x_387_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_x_320_, v_ks_383_, v_vs_384_, v___x_385_, v___x_386_);
lean_dec_ref(v_vs_384_);
lean_dec_ref(v_ks_383_);
return v___x_387_;
}
else
{
return v_newNode_377_;
}
}
else
{
return v_newNode_377_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(size_t v_depth_390_, lean_object* v_keys_391_, lean_object* v_vals_392_, lean_object* v_i_393_, lean_object* v_entries_394_){
_start:
{
lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_395_ = lean_array_get_size(v_keys_391_);
v___x_396_ = lean_nat_dec_lt(v_i_393_, v___x_395_);
if (v___x_396_ == 0)
{
lean_dec(v_i_393_);
return v_entries_394_;
}
else
{
lean_object* v_k_397_; lean_object* v_v_398_; uint64_t v___x_399_; size_t v_h_400_; size_t v___x_401_; lean_object* v___x_402_; size_t v___x_403_; size_t v___x_404_; size_t v___x_405_; size_t v_h_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v_k_397_ = lean_array_fget_borrowed(v_keys_391_, v_i_393_);
v_v_398_ = lean_array_fget_borrowed(v_vals_392_, v_i_393_);
v___x_399_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_k_397_);
v_h_400_ = lean_uint64_to_usize(v___x_399_);
v___x_401_ = ((size_t)5ULL);
v___x_402_ = lean_unsigned_to_nat(1u);
v___x_403_ = ((size_t)1ULL);
v___x_404_ = lean_usize_sub(v_depth_390_, v___x_403_);
v___x_405_ = lean_usize_mul(v___x_401_, v___x_404_);
v_h_406_ = lean_usize_shift_right(v_h_400_, v___x_405_);
v___x_407_ = lean_nat_add(v_i_393_, v___x_402_);
lean_dec(v_i_393_);
lean_inc(v_v_398_);
lean_inc(v_k_397_);
v___x_408_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_entries_394_, v_h_406_, v_depth_390_, v_k_397_, v_v_398_);
v_i_393_ = v___x_407_;
v_entries_394_ = v___x_408_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_depth_410_, lean_object* v_keys_411_, lean_object* v_vals_412_, lean_object* v_i_413_, lean_object* v_entries_414_){
_start:
{
size_t v_depth_boxed_415_; lean_object* v_res_416_; 
v_depth_boxed_415_ = lean_unbox_usize(v_depth_410_);
lean_dec(v_depth_410_);
v_res_416_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_depth_boxed_415_, v_keys_411_, v_vals_412_, v_i_413_, v_entries_414_);
lean_dec_ref(v_vals_412_);
lean_dec_ref(v_keys_411_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___boxed(lean_object* v_x_417_, lean_object* v_x_418_, lean_object* v_x_419_, lean_object* v_x_420_, lean_object* v_x_421_){
_start:
{
size_t v_x_1895__boxed_422_; size_t v_x_1896__boxed_423_; lean_object* v_res_424_; 
v_x_1895__boxed_422_ = lean_unbox_usize(v_x_418_);
lean_dec(v_x_418_);
v_x_1896__boxed_423_ = lean_unbox_usize(v_x_419_);
lean_dec(v_x_419_);
v_res_424_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_417_, v_x_1895__boxed_422_, v_x_1896__boxed_423_, v_x_420_, v_x_421_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(lean_object* v_x_425_, lean_object* v_x_426_, lean_object* v_x_427_){
_start:
{
uint64_t v___x_428_; size_t v___x_429_; size_t v___x_430_; lean_object* v___x_431_; 
v___x_428_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_426_);
v___x_429_ = lean_uint64_to_usize(v___x_428_);
v___x_430_ = ((size_t)1ULL);
v___x_431_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_425_, v___x_429_, v___x_430_, v_x_426_, v_x_427_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(lean_object* v_s_432_, lean_object* v_i_433_, lean_object* v_b_434_){
_start:
{
lean_object* v_ordered_435_; lean_object* v_index_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_446_; 
v_ordered_435_ = lean_ctor_get(v_s_432_, 0);
v_index_436_ = lean_ctor_get(v_s_432_, 1);
v_isSharedCheck_446_ = !lean_is_exclusive(v_s_432_);
if (v_isSharedCheck_446_ == 0)
{
v___x_438_ = v_s_432_;
v_isShared_439_ = v_isSharedCheck_446_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_index_436_);
lean_inc(v_ordered_435_);
lean_dec(v_s_432_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_446_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v_lin_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_444_; 
v_lin_440_ = lean_ctor_get(v_b_434_, 0);
lean_inc_ref(v_lin_440_);
lean_inc(v_i_433_);
v___x_441_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_i_433_, v_b_434_, v_ordered_435_);
v___x_442_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(v_index_436_, v_lin_440_, v_i_433_);
if (v_isShared_439_ == 0)
{
lean_ctor_set(v___x_438_, 1, v___x_442_);
lean_ctor_set(v___x_438_, 0, v___x_441_);
v___x_444_ = v___x_438_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_441_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0(lean_object* v_00_u03b2_447_, lean_object* v_k_448_, lean_object* v_v_449_, lean_object* v_t_450_, lean_object* v_hl_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_k_448_, v_v_449_, v_t_450_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1(lean_object* v_00_u03b2_453_, lean_object* v_x_454_, lean_object* v_x_455_, lean_object* v_x_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(v_x_454_, v_x_455_, v_x_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(lean_object* v_00_u03b2_458_, lean_object* v_x_459_, size_t v_x_460_, size_t v_x_461_, lean_object* v_x_462_, lean_object* v_x_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_459_, v_x_460_, v_x_461_, v_x_462_, v_x_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___boxed(lean_object* v_00_u03b2_465_, lean_object* v_x_466_, lean_object* v_x_467_, lean_object* v_x_468_, lean_object* v_x_469_, lean_object* v_x_470_){
_start:
{
size_t v_x_2091__boxed_471_; size_t v_x_2092__boxed_472_; lean_object* v_res_473_; 
v_x_2091__boxed_471_ = lean_unbox_usize(v_x_467_);
lean_dec(v_x_467_);
v_x_2092__boxed_472_ = lean_unbox_usize(v_x_468_);
lean_dec(v_x_468_);
v_res_473_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(v_00_u03b2_465_, v_x_466_, v_x_2091__boxed_471_, v_x_2092__boxed_472_, v_x_469_, v_x_470_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_474_, lean_object* v_n_475_, lean_object* v_k_476_, lean_object* v_v_477_){
_start:
{
lean_object* v___x_478_; 
v___x_478_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(v_n_475_, v_k_476_, v_v_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_479_, size_t v_depth_480_, lean_object* v_keys_481_, lean_object* v_vals_482_, lean_object* v_heq_483_, lean_object* v_i_484_, lean_object* v_entries_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_depth_480_, v_keys_481_, v_vals_482_, v_i_484_, v_entries_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_487_, lean_object* v_depth_488_, lean_object* v_keys_489_, lean_object* v_vals_490_, lean_object* v_heq_491_, lean_object* v_i_492_, lean_object* v_entries_493_){
_start:
{
size_t v_depth_boxed_494_; lean_object* v_res_495_; 
v_depth_boxed_494_ = lean_unbox_usize(v_depth_488_);
lean_dec(v_depth_488_);
v_res_495_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(v_00_u03b2_487_, v_depth_boxed_494_, v_keys_489_, v_vals_490_, v_heq_491_, v_i_492_, v_entries_493_);
lean_dec_ref(v_vals_490_);
lean_dec_ref(v_keys_489_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_496_, lean_object* v_x_497_, lean_object* v_x_498_, lean_object* v_x_499_, lean_object* v_x_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(v_x_497_, v_x_498_, v_x_499_, v_x_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(lean_object* v_t_502_, lean_object* v_k_503_){
_start:
{
if (!lean_is_scalar(v_t_502_))
{
lean_object* v_k_504_; lean_object* v_v_505_; lean_object* v_l_506_; lean_object* v_r_507_; uint8_t v___x_508_; 
v_k_504_ = lean_ctor_get(v_t_502_, 1);
v_v_505_ = lean_ctor_get(v_t_502_, 2);
v_l_506_ = lean_ctor_get(v_t_502_, 3);
v_r_507_ = lean_ctor_get(v_t_502_, 4);
v___x_508_ = lean_int_dec_lt(v_k_503_, v_k_504_);
if (v___x_508_ == 0)
{
uint8_t v___x_509_; 
v___x_509_ = lean_int_dec_eq(v_k_503_, v_k_504_);
if (v___x_509_ == 0)
{
v_t_502_ = v_r_507_;
goto _start;
}
else
{
lean_object* v___x_511_; 
lean_inc(v_v_505_);
v___x_511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_511_, 0, v_v_505_);
return v___x_511_;
}
}
else
{
v_t_502_ = v_l_506_;
goto _start;
}
}
else
{
lean_object* v___x_513_; 
v___x_513_ = lean_box(0);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg___boxed(lean_object* v_t_514_, lean_object* v_k_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_514_, v_k_515_);
lean_dec(v_k_515_);
lean_dec(v_t_514_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_517_, lean_object* v_vals_518_, lean_object* v_k_519_, lean_object* v_miss_520_, size_t v_i_521_){
_start:
{
size_t v___x_522_; uint8_t v___x_523_; 
v___x_522_ = lean_array_size(v_keys_517_);
v___x_523_ = lean_usize_dec_lt(v_i_521_, v___x_522_);
if (v___x_523_ == 0)
{
lean_inc(v_miss_520_);
return v_miss_520_;
}
else
{
lean_object* v_key_524_; uint8_t v___x_525_; 
v_key_524_ = lean_array_uget_borrowed(v_keys_517_, v_i_521_);
v___x_525_ = l_Int_Internal_Linear_instBEqPoly_beq(v_k_519_, v_key_524_);
if (v___x_525_ == 0)
{
size_t v___x_526_; size_t v___x_527_; 
v___x_526_ = ((size_t)1ULL);
v___x_527_ = lean_usize_add(v_i_521_, v___x_526_);
v_i_521_ = v___x_527_;
goto _start;
}
else
{
lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_529_ = lean_array_uget_borrowed(v_vals_518_, v_i_521_);
lean_inc(v___x_529_);
v___x_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
return v___x_530_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_531_, lean_object* v_vals_532_, lean_object* v_k_533_, lean_object* v_miss_534_, lean_object* v_i_535_){
_start:
{
size_t v_i_boxed_536_; lean_object* v_res_537_; 
v_i_boxed_536_ = lean_unbox_usize(v_i_535_);
lean_dec(v_i_535_);
v_res_537_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_531_, v_vals_532_, v_k_533_, v_miss_534_, v_i_boxed_536_);
lean_dec(v_miss_534_);
lean_dec_ref(v_k_533_);
lean_dec_ref(v_vals_532_);
lean_dec_ref(v_keys_531_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_538_, size_t v_x_539_, lean_object* v_x_540_){
_start:
{
if (lean_ptr_tag(v_x_538_) == 0)
{
lean_object* v_es_541_; lean_object* v___x_542_; size_t v___x_543_; size_t v___x_544_; lean_object* v_j_545_; lean_object* v___x_546_; 
v_es_541_ = lean_ctor_get(v_x_538_, 0);
v___x_542_ = lean_box(2);
v___x_543_ = ((size_t)31ULL);
v___x_544_ = lean_usize_land(v_x_539_, v___x_543_);
v_j_545_ = lean_usize_to_nat(v___x_544_);
v___x_546_ = lean_array_get_borrowed(v___x_542_, v_es_541_, v_j_545_);
lean_dec(v_j_545_);
switch(lean_obj_tag(v___x_546_))
{
case 0:
{
lean_object* v_key_547_; lean_object* v_val_548_; uint8_t v___x_549_; 
v_key_547_ = lean_ctor_get(v___x_546_, 0);
v_val_548_ = lean_ctor_get(v___x_546_, 1);
v___x_549_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_540_, v_key_547_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; 
v___x_550_ = lean_box(0);
return v___x_550_;
}
else
{
lean_object* v___x_551_; 
lean_inc(v_val_548_);
v___x_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_551_, 0, v_val_548_);
return v___x_551_;
}
}
case 1:
{
lean_object* v_node_552_; size_t v___x_553_; size_t v___x_554_; 
v_node_552_ = lean_ctor_get(v___x_546_, 0);
v___x_553_ = ((size_t)5ULL);
v___x_554_ = lean_usize_shift_right(v_x_539_, v___x_553_);
v_x_538_ = v_node_552_;
v_x_539_ = v___x_554_;
goto _start;
}
case 2:
{
lean_object* v___x_556_; 
v___x_556_ = lean_box(0);
return v___x_556_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_557_; lean_object* v_vs_558_; lean_object* v___x_559_; size_t v_i_560_; lean_object* v___x_561_; 
v_ks_557_ = lean_ctor_get(v_x_538_, 0);
v_vs_558_ = lean_ctor_get(v_x_538_, 1);
v___x_559_ = lean_box(0);
v_i_560_ = ((size_t)0ULL);
v___x_561_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_557_, v_vs_558_, v_x_540_, v___x_559_, v_i_560_);
return v___x_561_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_562_, lean_object* v_x_563_, lean_object* v_x_564_){
_start:
{
size_t v_x_321__boxed_565_; lean_object* v_res_566_; 
v_x_321__boxed_565_ = lean_unbox_usize(v_x_563_);
lean_dec(v_x_563_);
v_res_566_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_562_, v_x_321__boxed_565_, v_x_564_);
lean_dec_ref(v_x_564_);
lean_dec_ref(v_x_562_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(lean_object* v_x_567_, lean_object* v_x_568_){
_start:
{
uint64_t v___x_569_; size_t v___x_570_; lean_object* v___x_571_; 
v___x_569_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_568_);
v___x_570_ = lean_uint64_to_usize(v___x_569_);
v___x_571_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_567_, v___x_570_, v_x_568_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg___boxed(lean_object* v_x_572_, lean_object* v_x_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_572_, v_x_573_);
lean_dec_ref(v_x_573_);
lean_dec_ref(v_x_572_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(lean_object* v_s_575_, lean_object* v_lin_576_){
_start:
{
lean_object* v_ordered_577_; lean_object* v_index_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_598_; 
v_ordered_577_ = lean_ctor_get(v_s_575_, 0);
v_index_578_ = lean_ctor_get(v_s_575_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_s_575_);
if (v_isSharedCheck_598_ == 0)
{
v___x_580_ = v_s_575_;
v_isShared_581_ = v_isSharedCheck_598_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_index_578_);
lean_inc(v_ordered_577_);
lean_dec(v_s_575_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_598_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; 
v___x_582_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_578_, v_lin_576_);
lean_dec_ref(v_index_578_);
if (!lean_is_scalar(v___x_582_))
{
lean_object* v_val_584_; lean_object* v___x_585_; 
v_val_584_ = lean_ctor_get(v___x_582_, 0);
lean_inc(v_val_584_);
lean_dec_ref_known(v___x_582_, 1);
v___x_585_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_ordered_577_, v_val_584_);
lean_dec(v_ordered_577_);
if (!lean_is_scalar(v___x_585_))
{
lean_object* v_val_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_597_; 
v_val_587_ = lean_ctor_get(v___x_585_, 0);
v_isSharedCheck_597_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_597_ == 0)
{
v___x_589_ = v___x_585_;
v_isShared_590_ = v_isSharedCheck_597_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_val_587_);
lean_dec(v___x_585_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_597_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 1, v_val_587_);
lean_ctor_set(v___x_580_, 0, v_val_584_);
v___x_592_ = v___x_580_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v_val_584_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v_val_587_);
v___x_592_ = v_reuseFailAlloc_596_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
lean_object* v___x_594_; 
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 0, v___x_592_);
v___x_594_ = v___x_589_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_592_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
}
}
else
{
lean_object* v___x_586_; 
lean_dec(v_val_584_);
lean_del_object(v___x_580_);
v___x_586_ = lean_box(0);
return v___x_586_;
}
}
else
{
lean_object* v___x_583_; 
lean_del_object(v___x_580_);
lean_dec(v_ordered_577_);
v___x_583_ = lean_box(0);
return v___x_583_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f___boxed(lean_object* v_s_599_, lean_object* v_lin_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_s_599_, v_lin_600_);
lean_dec_ref(v_lin_600_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(lean_object* v_00_u03b2_602_, lean_object* v_x_603_, lean_object* v_x_604_){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_603_, v_x_604_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_606_, lean_object* v_x_607_, lean_object* v_x_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(v_00_u03b2_606_, v_x_607_, v_x_608_);
lean_dec_ref(v_x_608_);
lean_dec_ref(v_x_607_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(lean_object* v_00_u03b4_610_, lean_object* v_t_611_, lean_object* v_k_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_611_, v_k_612_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___boxed(lean_object* v_00_u03b4_614_, lean_object* v_t_615_, lean_object* v_k_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(v_00_u03b4_614_, v_t_615_, v_k_616_);
lean_dec(v_k_616_);
lean_dec(v_t_615_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_618_, lean_object* v_x_619_, size_t v_x_620_, lean_object* v_x_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_619_, v_x_620_, v_x_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_623_, lean_object* v_x_624_, lean_object* v_x_625_, lean_object* v_x_626_){
_start:
{
size_t v_x_430__boxed_627_; lean_object* v_res_628_; 
v_x_430__boxed_627_ = lean_unbox_usize(v_x_625_);
lean_dec(v_x_625_);
v_res_628_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(v_00_u03b2_623_, v_x_624_, v_x_430__boxed_627_, v_x_626_);
lean_dec_ref(v_x_626_);
lean_dec_ref(v_x_624_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_629_, lean_object* v_keys_630_, lean_object* v_vals_631_, lean_object* v_heq_632_, lean_object* v_k_633_, lean_object* v_miss_634_, size_t v_i_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_630_, v_vals_631_, v_k_633_, v_miss_634_, v_i_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_637_, lean_object* v_keys_638_, lean_object* v_vals_639_, lean_object* v_heq_640_, lean_object* v_k_641_, lean_object* v_miss_642_, lean_object* v_i_643_){
_start:
{
size_t v_i_boxed_644_; lean_object* v_res_645_; 
v_i_boxed_644_ = lean_unbox_usize(v_i_643_);
lean_dec(v_i_643_);
v_res_645_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_637_, v_keys_638_, v_vals_639_, v_heq_640_, v_k_641_, v_miss_642_, v_i_boxed_644_);
lean_dec(v_miss_642_);
lean_dec_ref(v_k_641_);
lean_dec_ref(v_vals_639_);
lean_dec_ref(v_keys_638_);
return v_res_645_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(lean_object* v_00_u03b1_652_){
_start:
{
lean_object* v___x_653_; uint8_t v___x_654_; 
v___x_653_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_654_ = l_Lean_Expr_isConstOf(v_00_u03b1_652_, v___x_653_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; uint8_t v___x_656_; 
v___x_655_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3));
v___x_656_ = l_Lean_Expr_isConstOf(v_00_u03b1_652_, v___x_655_);
return v___x_656_;
}
else
{
return v___x_654_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___boxed(lean_object* v_00_u03b1_657_){
_start:
{
uint8_t v_res_658_; lean_object* v_r_659_; 
v_res_658_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_00_u03b1_657_);
lean_dec_ref(v_00_u03b1_657_);
v_r_659_ = lean_box(v_res_658_);
return v_r_659_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(lean_object* v_e_668_){
_start:
{
lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_669_ = l_Lean_Expr_cleanupAnnotations(v_e_668_);
v___x_670_ = l_Lean_Expr_isApp(v___x_669_);
if (v___x_670_ == 0)
{
lean_dec_ref(v___x_669_);
return v___x_670_;
}
else
{
lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_671_ = l_Lean_Expr_appFnCleanup___redArg(v___x_669_);
lean_dec_ref(v___x_669_);
v___x_672_ = l_Lean_Expr_isApp(v___x_671_);
if (v___x_672_ == 0)
{
lean_dec_ref(v___x_671_);
return v___x_672_;
}
else
{
lean_object* v___x_673_; uint8_t v___x_674_; 
v___x_673_ = l_Lean_Expr_appFnCleanup___redArg(v___x_671_);
lean_dec_ref(v___x_671_);
v___x_674_ = l_Lean_Expr_isApp(v___x_673_);
if (v___x_674_ == 0)
{
lean_dec_ref(v___x_673_);
return v___x_674_;
}
else
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_675_ = l_Lean_Expr_appFnCleanup___redArg(v___x_673_);
v___x_676_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_677_ = l_Lean_Expr_isConstOf(v___x_675_, v___x_676_);
if (v___x_677_ == 0)
{
uint8_t v___x_678_; 
lean_dec_ref(v___x_673_);
v___x_678_ = l_Lean_Expr_isApp(v___x_675_);
if (v___x_678_ == 0)
{
lean_dec_ref(v___x_675_);
return v___x_678_;
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; uint8_t v___x_681_; 
v___x_679_ = l_Lean_Expr_appFnCleanup___redArg(v___x_675_);
v___x_680_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_681_ = l_Lean_Expr_isConstOf(v___x_679_, v___x_680_);
lean_dec_ref(v___x_679_);
if (v___x_681_ == 0)
{
lean_dec_ref(v___x_675_);
return v___x_681_;
}
else
{
lean_object* v_arg_682_; uint8_t v___x_683_; 
v_arg_682_ = lean_ctor_get(v___x_675_, 1);
lean_inc_ref(v_arg_682_);
lean_dec_ref(v___x_675_);
v___x_683_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_682_);
lean_dec_ref(v_arg_682_);
return v___x_683_;
}
}
}
else
{
lean_object* v_arg_684_; uint8_t v___x_685_; 
lean_dec_ref(v___x_675_);
v_arg_684_ = lean_ctor_get(v___x_673_, 1);
lean_inc_ref(v_arg_684_);
lean_dec_ref(v___x_673_);
v___x_685_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_684_);
lean_dec_ref(v_arg_684_);
return v___x_685_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___boxed(lean_object* v_e_686_){
_start:
{
uint8_t v_res_687_; lean_object* v_r_688_; 
v_res_687_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(v_e_686_);
lean_dec_ref(v_e_686_);
v_r_688_ = lean_box(v_res_687_);
return v_r_688_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(lean_object* v_e_689_, lean_object* v_a_690_){
_start:
{
lean_object* v___y_695_; uint8_t v___y_696_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_689_, v_a_690_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
if (v___y_696_ == 0)
{
lean_object* v___x_697_; uint8_t v___x_698_; 
v___x_697_ = l_Lean_Expr_cleanupAnnotations(v___y_695_);
lean_dec(v___y_695_);
v___x_698_ = l_Lean_Expr_isApp(v___x_697_);
if (v___x_698_ == 0)
{
lean_dec_ref(v___x_697_);
goto v___jp_692_;
}
else
{
lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_699_ = l_Lean_Expr_appFnCleanup___redArg(v___x_697_);
v___x_700_ = l_Lean_Expr_isApp(v___x_699_);
if (v___x_700_ == 0)
{
lean_dec_ref(v___x_699_);
lean_dec_ref(v___x_697_);
goto v___jp_692_;
}
else
{
lean_object* v___x_701_; uint8_t v___x_702_; 
v___x_701_ = l_Lean_Expr_appFnCleanup___redArg(v___x_699_);
v___x_702_ = l_Lean_Expr_isApp(v___x_701_);
if (v___x_702_ == 0)
{
lean_dec_ref(v___x_701_);
lean_dec_ref(v___x_699_);
lean_dec_ref(v___x_697_);
goto v___jp_692_;
}
else
{
lean_object* v_arg_703_; lean_object* v_arg_704_; lean_object* v_arg_705_; lean_object* v___x_706_; lean_object* v___x_707_; uint8_t v___x_708_; 
v_arg_703_ = lean_ctor_get(v___x_697_, 1);
lean_inc_ref(v_arg_703_);
lean_dec_ref(v___x_697_);
v_arg_704_ = lean_ctor_get(v___x_699_, 1);
lean_inc_ref(v_arg_704_);
lean_dec_ref(v___x_699_);
v_arg_705_ = lean_ctor_get(v___x_701_, 1);
lean_inc_ref(v_arg_705_);
v___x_706_ = l_Lean_Expr_appFnCleanup___redArg(v___x_701_);
lean_dec_ref(v___x_701_);
v___x_707_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_708_ = l_Lean_Expr_isConstOf(v___x_706_, v___x_707_);
if (v___x_708_ == 0)
{
uint8_t v___x_709_; 
v___x_709_ = l_Lean_Expr_isApp(v___x_706_);
if (v___x_709_ == 0)
{
lean_dec_ref(v___x_706_);
lean_dec_ref(v_arg_705_);
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
goto v___jp_692_;
}
else
{
lean_object* v___x_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v___x_710_ = l_Lean_Expr_appFnCleanup___redArg(v___x_706_);
v___x_711_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_712_ = l_Lean_Expr_isConstOf(v___x_710_, v___x_711_);
lean_dec_ref(v___x_710_);
if (v___x_712_ == 0)
{
lean_dec_ref(v___x_706_);
lean_dec_ref(v_arg_705_);
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
goto v___jp_692_;
}
else
{
lean_object* v_arg_713_; uint8_t v___x_714_; 
v_arg_713_ = lean_ctor_get(v___x_706_, 1);
lean_inc_ref(v_arg_713_);
lean_dec_ref(v___x_706_);
v___x_714_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; uint8_t v_tag_716_; 
lean_dec_ref(v_arg_713_);
lean_dec_ref(v_arg_705_);
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
v___x_715_ = lean_box(0);
v_tag_716_ = 0;
struct lean_results_1 _res = {v___x_715_, v_tag_716_};
return _res;
}
else
{
lean_object* v___x_717_; uint8_t v___x_718_; uint8_t v_____do__lift_720_; 
v___x_717_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_718_ = l_Lean_Expr_isConstOf(v_arg_713_, v___x_717_);
lean_dec_ref(v_arg_713_);
if (v___x_718_ == 0)
{
lean_object* v___y_726_; uint8_t v___y_727_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLEInt___redArg(v_arg_705_, v_a_690_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
if (v___y_727_ == 0)
{
uint8_t v___x_728_; 
v___x_728_ = lean_unbox(v___y_726_);
lean_dec(v___y_726_);
v_____do__lift_720_ = v___x_728_;
goto v___jp_719_;
}
else
{
uint8_t v_tag_729_; 
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
v_tag_729_ = 1;
struct lean_results_1 _res = {v___y_726_, v_tag_729_};
return _res;
}
}
else
{
lean_object* v___y_730_; uint8_t v___y_731_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLENat___redArg(v_arg_705_, v_a_690_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
uint8_t v___x_732_; 
v___x_732_ = lean_unbox(v___y_730_);
lean_dec(v___y_730_);
v_____do__lift_720_ = v___x_732_;
goto v___jp_719_;
}
else
{
uint8_t v_tag_733_; 
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
v_tag_733_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_733_};
return _res;
}
}
v___jp_719_:
{
if (v_____do__lift_720_ == 0)
{
lean_object* v___x_721_; uint8_t v_tag_722_; 
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
v___x_721_ = lean_box(0);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_721_, v_tag_722_};
return _res;
}
else
{
lean_object* v___x_723_; lean_object* v___x_724_; uint8_t v_tag_725_; 
v___x_723_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_723_, 0, v_arg_704_);
lean_ctor_set(v___x_723_, 1, v_arg_703_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*2, v___x_708_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*2 + 1, v___x_718_);
v___x_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
v_tag_725_ = 0;
struct lean_results_1 _res = {v___x_724_, v_tag_725_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v___x_734_; 
lean_dec_ref(v___x_706_);
v___x_734_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_705_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; uint8_t v_tag_736_; 
lean_dec_ref(v_arg_705_);
lean_dec_ref(v_arg_704_);
lean_dec_ref(v_arg_703_);
v___x_735_ = lean_box(0);
v_tag_736_ = 0;
struct lean_results_1 _res = {v___x_735_, v_tag_736_};
return _res;
}
else
{
lean_object* v___x_737_; uint8_t v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; uint8_t v_tag_741_; 
v___x_737_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_738_ = l_Lean_Expr_isConstOf(v_arg_705_, v___x_737_);
lean_dec_ref(v_arg_705_);
v___x_739_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_739_, 0, v_arg_704_);
lean_ctor_set(v___x_739_, 1, v_arg_703_);
lean_ctor_set_uint8(v___x_739_, sizeof(void*)*2, v___x_708_);
lean_ctor_set_uint8(v___x_739_, sizeof(void*)*2 + 1, v___x_738_);
v___x_740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_740_, 0, v___x_739_);
v_tag_741_ = 0;
struct lean_results_1 _res = {v___x_740_, v_tag_741_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_742_; 
v_tag_742_ = 1;
struct lean_results_1 _res = {v___y_695_, v_tag_742_};
return _res;
}
v___jp_692_:
{
lean_object* v___x_693_; uint8_t v_tag_694_; 
v___x_693_ = lean_box(0);
v_tag_694_ = 0;
struct lean_results_1 _res = {v___x_693_, v_tag_694_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg___boxed(lean_object* v_e_743_, lean_object* v_a_744_, lean_object* v_a_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_743_, v_a_744_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v_a_744_);
return v_res_746_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(lean_object* v_e_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_747_, v_a_749_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___boxed(lean_object* v_e_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(v_e_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v_a_759_);
lean_dec_ref(v_a_758_);
lean_dec(v_a_757_);
lean_dec_ref(v_a_756_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry_spec__0(lean_object* v_a_762_){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = lean_nat_to_int(v_a_762_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(lean_object* v_p_764_, lean_object* v_atom_765_, lean_object* v_entries_766_){
_start:
{
lean_object* v_k_767_; lean_object* v___x_768_; lean_object* v_lin_769_; lean_object* v___y_771_; 
v_k_767_ = l_Int_Internal_Linear_Poly_getConst(v_p_764_);
v___x_768_ = lean_int_neg(v_k_767_);
v_lin_769_ = l_Int_Internal_Linear_Poly_addConst(v_p_764_, v___x_768_);
lean_dec(v___x_768_);
if (lean_ptr_tag(v_lin_769_) == 0)
{
lean_dec_ref_known(v_lin_769_, 1);
lean_dec(v_k_767_);
lean_dec_ref(v_atom_765_);
return v_entries_766_;
}
else
{
lean_object* v_ordered_775_; 
v_ordered_775_ = lean_ctor_get(v_entries_766_, 0);
if (!lean_is_scalar(v_ordered_775_))
{
lean_object* v_size_776_; 
v_size_776_ = lean_ctor_get(v_ordered_775_, 0);
lean_inc(v_size_776_);
v___y_771_ = v_size_776_;
goto v___jp_770_;
}
else
{
lean_object* v___x_777_; 
v___x_777_ = lean_unsigned_to_nat(0u);
v___y_771_ = v___x_777_;
goto v___jp_770_;
}
}
v___jp_770_:
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_772_ = lean_nat_to_int(v___y_771_);
v___x_773_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_773_, 0, v_lin_769_);
lean_ctor_set(v___x_773_, 1, v_k_767_);
lean_ctor_set(v___x_773_, 2, v_atom_765_);
v___x_774_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_entries_766_, v___x_772_, v___x_773_);
return v___x_774_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_unsigned_to_nat(1u);
v___x_779_ = lean_nat_to_int(v___x_778_);
return v___x_779_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_780_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_781_ = lean_int_neg(v___x_780_);
return v___x_781_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(lean_object* v_gen_793_, lean_object* v_c_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___y_806_; uint8_t v___y_807_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_c_794_, v_a_802_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
if (v___y_807_ == 0)
{
if (lean_obj_tag(v___y_806_) == 1)
{
lean_object* v_val_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_874_; 
v_val_808_ = lean_ctor_get(v___y_806_, 0);
v_isSharedCheck_874_ = !lean_is_exclusive(v___y_806_);
if (v_isSharedCheck_874_ == 0)
{
v___x_810_ = v___y_806_;
v_isShared_811_ = v_isSharedCheck_874_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_val_808_);
lean_dec(v___y_806_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_874_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_a_812_; lean_object* v_b_813_; uint8_t v_isEq_814_; uint8_t v_isNat_815_; lean_object* v_fst_817_; lean_object* v_fst_818_; lean_object* v_snd_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; 
v_a_812_ = lean_ctor_get(v_val_808_, 0);
lean_inc_ref(v_a_812_);
v_b_813_ = lean_ctor_get(v_val_808_, 1);
lean_inc_ref(v_b_813_);
v_isEq_814_ = lean_ctor_get_uint8(v_val_808_, sizeof(void*)*2);
v_isNat_815_ = lean_ctor_get_uint8(v_val_808_, sizeof(void*)*2 + 1);
lean_dec(v_val_808_);
if (v_isNat_815_ == 0)
{
lean_object* v___x_853_; 
lean_del_object(v___x_810_);
v___x_853_ = lean_box(0);
v_fst_817_ = v_a_812_;
v_fst_818_ = v_b_813_;
v_snd_819_ = v___x_853_;
v___y_820_ = v_a_795_;
v___y_821_ = v_a_796_;
v___y_822_ = v_a_797_;
v___y_823_ = v_a_798_;
v___y_824_ = v_a_799_;
v___y_825_ = v_a_800_;
v___y_826_ = v_a_801_;
v___y_827_ = v_a_802_;
v___y_828_ = v_a_803_;
v___y_829_ = v_a_804_;
goto v___jp_816_;
}
else
{
lean_object* v___y_854_; uint8_t v___y_855_; 
lean_inc_ref(v_a_812_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_a_812_, v_a_795_, v_a_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
lean_object* v_fst_856_; lean_object* v_snd_857_; lean_object* v___y_858_; uint8_t v___y_859_; 
v_fst_856_ = lean_ctor_get(v___y_854_, 0);
lean_inc(v_fst_856_);
v_snd_857_ = lean_ctor_get(v___y_854_, 1);
lean_inc(v_snd_857_);
lean_dec(v___y_854_);
lean_inc_ref(v_b_813_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_b_813_, v_a_795_, v_a_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
lean_object* v_fst_860_; lean_object* v_snd_861_; lean_object* v___y_863_; 
v_fst_860_ = lean_ctor_get(v___y_858_, 0);
lean_inc(v_fst_860_);
v_snd_861_ = lean_ctor_get(v___y_858_, 1);
lean_inc(v_snd_861_);
lean_dec(v___y_858_);
if (v_isEq_814_ == 0)
{
lean_object* v___x_870_; 
v___x_870_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4));
v___y_863_ = v___x_870_;
goto v___jp_862_;
}
else
{
lean_object* v___x_871_; 
v___x_871_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6));
v___y_863_ = v___x_871_;
goto v___jp_862_;
}
v___jp_862_:
{
lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_868_; 
v___x_864_ = lean_box(0);
lean_inc(v___y_863_);
v___x_865_ = l_Lean_mkConst(v___y_863_, v___x_864_);
lean_inc(v_fst_860_);
lean_inc(v_fst_856_);
v___x_866_ = l_Lean_mkApp6(v___x_865_, v_a_812_, v_b_813_, v_fst_856_, v_fst_860_, v_snd_857_, v_snd_861_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v___x_866_);
v___x_868_ = v___x_810_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_866_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
v_fst_817_ = v_fst_856_;
v_fst_818_ = v_fst_860_;
v_snd_819_ = v___x_868_;
v___y_820_ = v_a_795_;
v___y_821_ = v_a_796_;
v___y_822_ = v_a_797_;
v___y_823_ = v_a_798_;
v___y_824_ = v_a_799_;
v___y_825_ = v_a_800_;
v___y_826_ = v_a_801_;
v___y_827_ = v_a_802_;
v___y_828_ = v_a_803_;
v___y_829_ = v_a_804_;
goto v___jp_816_;
}
}
}
else
{
uint8_t v_tag_872_; 
lean_dec(v_snd_857_);
lean_dec(v_fst_856_);
lean_dec_ref(v_b_813_);
lean_dec_ref(v_a_812_);
lean_del_object(v___x_810_);
lean_dec(v_gen_793_);
v_tag_872_ = 1;
struct lean_results_1 _res = {v___y_858_, v_tag_872_};
return _res;
}
}
else
{
uint8_t v_tag_873_; 
lean_dec_ref(v_b_813_);
lean_dec_ref(v_a_812_);
lean_del_object(v___x_810_);
lean_dec(v_gen_793_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_854_, v_tag_873_};
return _res;
}
}
v___jp_816_:
{
lean_object* v___y_830_; uint8_t v___y_831_; 
lean_inc(v_gen_793_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_817_, v_gen_793_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
if (v___y_831_ == 0)
{
lean_object* v___y_832_; uint8_t v___y_833_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_818_, v_gen_793_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
if (v___y_833_ == 0)
{
lean_object* v___x_834_; lean_object* v___x_835_; 
lean_inc(v___y_832_);
lean_inc(v___y_830_);
v___x_834_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_834_, 0, v___y_830_);
lean_ctor_set(v___x_834_, 1, v___y_832_);
v___x_835_ = l_Int_Internal_Linear_Expr_norm(v___x_834_);
lean_dec_ref_known(v___x_834_, 2);
if (v_isEq_814_ == 0)
{
uint8_t v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; uint8_t v_tag_840_; 
v___x_836_ = 0;
v___x_837_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_837_, 0, v_snd_819_);
lean_ctor_set(v___x_837_, 1, v___y_830_);
lean_ctor_set(v___x_837_, 2, v___y_832_);
lean_ctor_set_uint8(v___x_837_, sizeof(void*)*3, v___x_836_);
v___x_838_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_839_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_835_, v___x_837_, v___x_838_);
v_tag_840_ = 0;
struct lean_results_1 _res = {v___x_839_, v_tag_840_};
return _res;
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v_tag_850_; 
v___x_841_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
lean_inc_ref(v___x_835_);
v___x_842_ = l_Int_Internal_Linear_Poly_mul(v___x_835_, v___x_841_);
v___x_843_ = 2;
lean_inc(v___y_832_);
lean_inc(v___y_830_);
lean_inc(v_snd_819_);
v___x_844_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_844_, 0, v_snd_819_);
lean_ctor_set(v___x_844_, 1, v___y_830_);
lean_ctor_set(v___x_844_, 2, v___y_832_);
lean_ctor_set_uint8(v___x_844_, sizeof(void*)*3, v___x_843_);
v___x_845_ = 1;
v___x_846_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_846_, 0, v_snd_819_);
lean_ctor_set(v___x_846_, 1, v___y_830_);
lean_ctor_set(v___x_846_, 2, v___y_832_);
lean_ctor_set_uint8(v___x_846_, sizeof(void*)*3, v___x_845_);
v___x_847_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_848_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_835_, v___x_846_, v___x_847_);
v___x_849_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_842_, v___x_844_, v___x_848_);
v_tag_850_ = 0;
struct lean_results_1 _res = {v___x_849_, v_tag_850_};
return _res;
}
}
else
{
uint8_t v_tag_851_; 
lean_dec(v___y_830_);
lean_dec(v_snd_819_);
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_832_, v_tag_851_};
return _res;
}
}
else
{
uint8_t v_tag_852_; 
lean_dec(v_snd_819_);
lean_dec_ref(v_fst_818_);
lean_dec(v_gen_793_);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_830_, v_tag_852_};
return _res;
}
}
}
}
else
{
lean_object* v___x_875_; uint8_t v_tag_876_; 
lean_dec(v___y_806_);
lean_dec(v_gen_793_);
v___x_875_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v_tag_876_ = 0;
struct lean_results_1 _res = {v___x_875_, v_tag_876_};
return _res;
}
}
else
{
uint8_t v_tag_877_; 
lean_dec(v_gen_793_);
v_tag_877_ = 1;
struct lean_results_1 _res = {v___y_806_, v_tag_877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___boxed(lean_object* v_gen_878_, lean_object* v_c_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v_res_891_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_gen_878_, v_c_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_);
v_res_891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_891_, 0, _res.v0);
}
lean_dec(v_a_889_);
lean_dec_ref(v_a_888_);
lean_dec(v_a_887_);
lean_dec_ref(v_a_886_);
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec(v_a_883_);
lean_dec_ref(v_a_882_);
lean_dec(v_a_881_);
lean_dec(v_a_880_);
return v_res_891_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(lean_object* v_b_892_, lean_object* v_k_893_, lean_object* v_t_894_){
_start:
{
if (!lean_is_scalar(v_t_894_))
{
lean_object* v_size_895_; lean_object* v_k_896_; lean_object* v_v_897_; lean_object* v_l_898_; lean_object* v_r_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_922_; 
v_size_895_ = lean_ctor_get(v_t_894_, 0);
v_k_896_ = lean_ctor_get(v_t_894_, 1);
v_v_897_ = lean_ctor_get(v_t_894_, 2);
v_l_898_ = lean_ctor_get(v_t_894_, 3);
v_r_899_ = lean_ctor_get(v_t_894_, 4);
v_isSharedCheck_922_ = !lean_is_exclusive(v_t_894_);
if (v_isSharedCheck_922_ == 0)
{
v___x_901_ = v_t_894_;
v_isShared_902_ = v_isSharedCheck_922_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_r_899_);
lean_inc(v_l_898_);
lean_inc(v_v_897_);
lean_inc(v_k_896_);
lean_inc(v_size_895_);
lean_dec(v_t_894_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_922_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
uint8_t v___x_903_; 
v___x_903_ = lean_int_dec_lt(v_k_893_, v_k_896_);
if (v___x_903_ == 0)
{
uint8_t v___x_904_; 
v___x_904_ = lean_int_dec_eq(v_k_893_, v_k_896_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_907_; 
v___x_905_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_892_, v_k_893_, v_r_899_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 4, v___x_905_);
v___x_907_ = v___x_901_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_size_895_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_k_896_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v_v_897_);
lean_ctor_set(v_reuseFailAlloc_908_, 3, v_l_898_);
lean_ctor_set(v_reuseFailAlloc_908_, 4, v___x_905_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
else
{
lean_object* v_k_909_; lean_object* v_k_910_; uint8_t v___x_911_; 
lean_dec(v_k_896_);
v_k_909_ = lean_ctor_get(v_v_897_, 1);
v_k_910_ = lean_ctor_get(v_b_892_, 1);
v___x_911_ = lean_int_dec_lt(v_k_909_, v_k_910_);
if (v___x_911_ == 0)
{
lean_object* v___x_913_; 
lean_dec_ref(v_b_892_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v_k_893_);
v___x_913_ = v___x_901_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_size_895_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v_k_893_);
lean_ctor_set(v_reuseFailAlloc_914_, 2, v_v_897_);
lean_ctor_set(v_reuseFailAlloc_914_, 3, v_l_898_);
lean_ctor_set(v_reuseFailAlloc_914_, 4, v_r_899_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
else
{
lean_object* v___x_916_; 
lean_dec(v_v_897_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 2, v_b_892_);
lean_ctor_set(v___x_901_, 1, v_k_893_);
v___x_916_ = v___x_901_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_size_895_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_k_893_);
lean_ctor_set(v_reuseFailAlloc_917_, 2, v_b_892_);
lean_ctor_set(v_reuseFailAlloc_917_, 3, v_l_898_);
lean_ctor_set(v_reuseFailAlloc_917_, 4, v_r_899_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
}
}
else
{
lean_object* v___x_918_; lean_object* v___x_920_; 
v___x_918_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_892_, v_k_893_, v_l_898_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 3, v___x_918_);
v___x_920_ = v___x_901_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_size_895_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_k_896_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_v_897_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v___x_918_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_r_899_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
}
else
{
lean_dec(v_k_893_);
lean_dec_ref(v_b_892_);
return v_t_894_;
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0(void){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_923_ = lean_unsigned_to_nat(0u);
v___x_924_ = lean_nat_to_int(v___x_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(lean_object* v_init_925_, lean_object* v_x_926_){
_start:
{
if (!lean_is_scalar(v_x_926_))
{
lean_object* v_v_927_; lean_object* v_l_928_; lean_object* v_r_929_; lean_object* v___x_930_; lean_object* v_ordered_931_; lean_object* v_index_932_; lean_object* v_lin_933_; lean_object* v___x_934_; 
v_v_927_ = lean_ctor_get(v_x_926_, 2);
lean_inc(v_v_927_);
v_l_928_ = lean_ctor_get(v_x_926_, 3);
lean_inc(v_l_928_);
v_r_929_ = lean_ctor_get(v_x_926_, 4);
lean_inc(v_r_929_);
lean_dec_ref_known(v_x_926_, 5);
v___x_930_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_925_, v_l_928_);
v_ordered_931_ = lean_ctor_get(v___x_930_, 0);
v_index_932_ = lean_ctor_get(v___x_930_, 1);
v_lin_933_ = lean_ctor_get(v_v_927_, 0);
v___x_934_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_932_, v_lin_933_);
if (lean_obj_tag(v___x_934_) == 1)
{
lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_944_; 
lean_inc_ref(v_index_932_);
lean_inc(v_ordered_931_);
v_isSharedCheck_944_ = !lean_is_exclusive(v___x_930_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; lean_object* v_unused_946_; 
v_unused_945_ = lean_ctor_get(v___x_930_, 1);
lean_dec(v_unused_945_);
v_unused_946_ = lean_ctor_get(v___x_930_, 0);
lean_dec(v_unused_946_);
v___x_936_ = v___x_930_;
v_isShared_937_ = v_isSharedCheck_944_;
goto v_resetjp_935_;
}
else
{
lean_dec(v___x_930_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_944_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v_val_938_; lean_object* v___x_939_; lean_object* v___x_941_; 
v_val_938_ = lean_ctor_get(v___x_934_, 0);
lean_inc(v_val_938_);
lean_dec_ref_known(v___x_934_, 1);
v___x_939_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_v_927_, v_val_938_, v_ordered_931_);
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 0, v___x_939_);
v___x_941_ = v___x_936_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v_index_932_);
v___x_941_ = v_reuseFailAlloc_943_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
v_init_925_ = v___x_941_;
v_x_926_ = v_r_929_;
goto _start;
}
}
}
else
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
lean_dec(v___x_934_);
v___x_947_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_948_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_ordered_931_, v___x_947_);
v___x_949_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_950_ = lean_int_add(v___x_948_, v___x_949_);
lean_dec(v___x_948_);
v___x_951_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_930_, v___x_950_, v_v_927_);
v_init_925_ = v___x_951_;
v_x_926_ = v_r_929_;
goto _start;
}
}
else
{
return v_init_925_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(lean_object* v_k_953_, lean_object* v_t_954_){
_start:
{
if (!lean_is_scalar(v_t_954_))
{
lean_object* v_k_955_; lean_object* v_v_956_; lean_object* v_l_957_; lean_object* v_r_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_1586_; 
v_k_955_ = lean_ctor_get(v_t_954_, 1);
v_v_956_ = lean_ctor_get(v_t_954_, 2);
v_l_957_ = lean_ctor_get(v_t_954_, 3);
v_r_958_ = lean_ctor_get(v_t_954_, 4);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_t_954_);
if (v_isSharedCheck_1586_ == 0)
{
lean_object* v_unused_1587_; 
v_unused_1587_ = lean_ctor_get(v_t_954_, 0);
lean_dec(v_unused_1587_);
v___x_960_ = v_t_954_;
v_isShared_961_ = v_isSharedCheck_1586_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_r_958_);
lean_inc(v_l_957_);
lean_inc(v_v_956_);
lean_inc(v_k_955_);
lean_dec(v_t_954_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_1586_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
uint8_t v___x_962_; 
v___x_962_ = lean_int_dec_lt(v_k_953_, v_k_955_);
if (v___x_962_ == 0)
{
uint8_t v___x_963_; 
v___x_963_ = lean_int_dec_eq(v_k_953_, v_k_955_);
if (v___x_963_ == 0)
{
lean_object* v_impl_964_; lean_object* v___x_965_; 
v_impl_964_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_953_, v_r_958_);
v___x_965_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_964_))
{
if (!lean_is_scalar(v_l_957_))
{
lean_object* v_size_966_; lean_object* v_size_967_; lean_object* v_k_968_; lean_object* v_v_969_; lean_object* v_l_970_; lean_object* v_r_971_; lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v___x_974_; 
v_size_966_ = lean_ctor_get(v_impl_964_, 0);
v_size_967_ = lean_ctor_get(v_l_957_, 0);
v_k_968_ = lean_ctor_get(v_l_957_, 1);
v_v_969_ = lean_ctor_get(v_l_957_, 2);
v_l_970_ = lean_ctor_get(v_l_957_, 3);
v_r_971_ = lean_ctor_get(v_l_957_, 4);
lean_inc(v_r_971_);
v___x_972_ = lean_unsigned_to_nat(3u);
v___x_973_ = lean_nat_mul(v___x_972_, v_size_966_);
v___x_974_ = lean_nat_dec_lt(v___x_973_, v_size_967_);
lean_dec(v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_978_; 
lean_dec(v_r_971_);
v___x_975_ = lean_nat_add(v___x_965_, v_size_967_);
v___x_976_ = lean_nat_add(v___x_975_, v_size_966_);
lean_dec(v___x_975_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_impl_964_);
lean_ctor_set(v___x_960_, 0, v___x_976_);
v___x_978_ = v___x_960_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v___x_976_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_979_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_979_, 3, v_l_957_);
lean_ctor_set(v_reuseFailAlloc_979_, 4, v_impl_964_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
return v___x_978_;
}
}
else
{
lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1036_; 
lean_inc(v_l_970_);
lean_inc(v_v_969_);
lean_inc(v_k_968_);
lean_inc(v_size_967_);
v_isSharedCheck_1036_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1036_ == 0)
{
lean_object* v_unused_1037_; lean_object* v_unused_1038_; lean_object* v_unused_1039_; lean_object* v_unused_1040_; lean_object* v_unused_1041_; 
v_unused_1037_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1037_);
v_unused_1038_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1038_);
v_unused_1039_ = lean_ctor_get(v_l_957_, 2);
lean_dec(v_unused_1039_);
v_unused_1040_ = lean_ctor_get(v_l_957_, 1);
lean_dec(v_unused_1040_);
v_unused_1041_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1041_);
v___x_981_ = v_l_957_;
v_isShared_982_ = v_isSharedCheck_1036_;
goto v_resetjp_980_;
}
else
{
lean_dec(v_l_957_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1036_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v_size_983_; lean_object* v_size_984_; lean_object* v_k_985_; lean_object* v_v_986_; lean_object* v_l_987_; lean_object* v_r_988_; lean_object* v___x_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v_size_983_ = lean_ctor_get(v_l_970_, 0);
v_size_984_ = lean_ctor_get(v_r_971_, 0);
v_k_985_ = lean_ctor_get(v_r_971_, 1);
v_v_986_ = lean_ctor_get(v_r_971_, 2);
v_l_987_ = lean_ctor_get(v_r_971_, 3);
v_r_988_ = lean_ctor_get(v_r_971_, 4);
v___x_989_ = lean_unsigned_to_nat(2u);
v___x_990_ = lean_nat_mul(v___x_989_, v_size_983_);
v___x_991_ = lean_nat_dec_lt(v_size_984_, v___x_990_);
lean_dec(v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1020_; 
lean_inc(v_r_988_);
lean_inc(v_l_987_);
lean_inc(v_v_986_);
lean_inc(v_k_985_);
v_isSharedCheck_1020_ = !lean_is_exclusive(v_r_971_);
if (v_isSharedCheck_1020_ == 0)
{
lean_object* v_unused_1021_; lean_object* v_unused_1022_; lean_object* v_unused_1023_; lean_object* v_unused_1024_; lean_object* v_unused_1025_; 
v_unused_1021_ = lean_ctor_get(v_r_971_, 4);
lean_dec(v_unused_1021_);
v_unused_1022_ = lean_ctor_get(v_r_971_, 3);
lean_dec(v_unused_1022_);
v_unused_1023_ = lean_ctor_get(v_r_971_, 2);
lean_dec(v_unused_1023_);
v_unused_1024_ = lean_ctor_get(v_r_971_, 1);
lean_dec(v_unused_1024_);
v_unused_1025_ = lean_ctor_get(v_r_971_, 0);
lean_dec(v_unused_1025_);
v___x_993_ = v_r_971_;
v_isShared_994_ = v_isSharedCheck_1020_;
goto v_resetjp_992_;
}
else
{
lean_dec(v_r_971_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1020_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v___x_1008_; lean_object* v___y_1010_; 
v___x_995_ = lean_nat_add(v___x_965_, v_size_967_);
lean_dec(v_size_967_);
v___x_996_ = lean_nat_add(v___x_995_, v_size_966_);
lean_dec(v___x_995_);
v___x_1008_ = lean_nat_add(v___x_965_, v_size_983_);
if (!lean_is_scalar(v_l_987_))
{
lean_object* v_size_1018_; 
v_size_1018_ = lean_ctor_get(v_l_987_, 0);
lean_inc(v_size_1018_);
v___y_1010_ = v_size_1018_;
goto v___jp_1009_;
}
else
{
lean_object* v___x_1019_; 
v___x_1019_ = lean_unsigned_to_nat(0u);
v___y_1010_ = v___x_1019_;
goto v___jp_1009_;
}
v___jp_997_:
{
lean_object* v___x_1001_; lean_object* v___x_1003_; 
v___x_1001_ = lean_nat_add(v___y_999_, v___y_1000_);
lean_dec(v___y_1000_);
lean_dec(v___y_999_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 4, v_impl_964_);
lean_ctor_set(v___x_993_, 3, v_r_988_);
lean_ctor_set(v___x_993_, 2, v_v_956_);
lean_ctor_set(v___x_993_, 1, v_k_955_);
lean_ctor_set(v___x_993_, 0, v___x_1001_);
v___x_1003_ = v___x_993_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1001_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1007_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1007_, 3, v_r_988_);
lean_ctor_set(v_reuseFailAlloc_1007_, 4, v_impl_964_);
v___x_1003_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
lean_object* v___x_1005_; 
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v___x_1003_);
lean_ctor_set(v___x_981_, 3, v___y_998_);
lean_ctor_set(v___x_981_, 2, v_v_986_);
lean_ctor_set(v___x_981_, 1, v_k_985_);
lean_ctor_set(v___x_981_, 0, v___x_996_);
v___x_1005_ = v___x_981_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_996_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_k_985_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_v_986_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v___y_998_);
lean_ctor_set(v_reuseFailAlloc_1006_, 4, v___x_1003_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
v___jp_1009_:
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1011_ = lean_nat_add(v___x_1008_, v___y_1010_);
lean_dec(v___y_1010_);
lean_dec(v___x_1008_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_l_987_);
lean_ctor_set(v___x_960_, 3, v_l_970_);
lean_ctor_set(v___x_960_, 2, v_v_969_);
lean_ctor_set(v___x_960_, 1, v_k_968_);
lean_ctor_set(v___x_960_, 0, v___x_1011_);
v___x_1013_ = v___x_960_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v___x_1011_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v_k_968_);
lean_ctor_set(v_reuseFailAlloc_1017_, 2, v_v_969_);
lean_ctor_set(v_reuseFailAlloc_1017_, 3, v_l_970_);
lean_ctor_set(v_reuseFailAlloc_1017_, 4, v_l_987_);
v___x_1013_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_nat_add(v___x_965_, v_size_966_);
if (!lean_is_scalar(v_r_988_))
{
lean_object* v_size_1015_; 
v_size_1015_ = lean_ctor_get(v_r_988_, 0);
lean_inc(v_size_1015_);
v___y_998_ = v___x_1013_;
v___y_999_ = v___x_1014_;
v___y_1000_ = v_size_1015_;
goto v___jp_997_;
}
else
{
lean_object* v___x_1016_; 
v___x_1016_ = lean_unsigned_to_nat(0u);
v___y_998_ = v___x_1013_;
v___y_999_ = v___x_1014_;
v___y_1000_ = v___x_1016_;
goto v___jp_997_;
}
}
}
}
}
else
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1031_; 
v___x_1026_ = lean_nat_add(v___x_965_, v_size_967_);
lean_dec(v_size_967_);
v___x_1027_ = lean_nat_add(v___x_1026_, v_size_966_);
lean_dec(v___x_1026_);
v___x_1028_ = lean_nat_add(v___x_965_, v_size_966_);
v___x_1029_ = lean_nat_add(v___x_1028_, v_size_984_);
lean_dec(v___x_1028_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v_impl_964_);
lean_ctor_set(v___x_981_, 3, v_r_971_);
lean_ctor_set(v___x_981_, 2, v_v_956_);
lean_ctor_set(v___x_981_, 1, v_k_955_);
lean_ctor_set(v___x_981_, 0, v___x_1029_);
v___x_1031_ = v___x_981_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___x_1029_);
lean_ctor_set(v_reuseFailAlloc_1035_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1035_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1035_, 3, v_r_971_);
lean_ctor_set(v_reuseFailAlloc_1035_, 4, v_impl_964_);
v___x_1031_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
lean_object* v___x_1033_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v___x_1031_);
lean_ctor_set(v___x_960_, 3, v_l_970_);
lean_ctor_set(v___x_960_, 2, v_v_969_);
lean_ctor_set(v___x_960_, 1, v_k_968_);
lean_ctor_set(v___x_960_, 0, v___x_1027_);
v___x_1033_ = v___x_960_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v___x_1027_);
lean_ctor_set(v_reuseFailAlloc_1034_, 1, v_k_968_);
lean_ctor_set(v_reuseFailAlloc_1034_, 2, v_v_969_);
lean_ctor_set(v_reuseFailAlloc_1034_, 3, v_l_970_);
lean_ctor_set(v_reuseFailAlloc_1034_, 4, v___x_1031_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
}
}
}
}
else
{
lean_object* v_size_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
v_size_1042_ = lean_ctor_get(v_impl_964_, 0);
v___x_1043_ = lean_nat_add(v___x_965_, v_size_1042_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_impl_964_);
lean_ctor_set(v___x_960_, 0, v___x_1043_);
v___x_1045_ = v___x_960_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1043_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1046_, 3, v_l_957_);
lean_ctor_set(v_reuseFailAlloc_1046_, 4, v_impl_964_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
else
{
if (!lean_is_scalar(v_l_957_))
{
lean_object* v_l_1047_; 
v_l_1047_ = lean_ctor_get(v_l_957_, 3);
if (!lean_is_scalar(v_l_1047_))
{
lean_object* v_r_1048_; 
lean_inc_ref(v_l_1047_);
v_r_1048_ = lean_ctor_get(v_l_957_, 4);
lean_inc(v_r_1048_);
if (!lean_is_scalar(v_r_1048_))
{
lean_object* v_size_1049_; lean_object* v_k_1050_; lean_object* v_v_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1064_; 
v_size_1049_ = lean_ctor_get(v_l_957_, 0);
v_k_1050_ = lean_ctor_get(v_l_957_, 1);
v_v_1051_ = lean_ctor_get(v_l_957_, 2);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1064_ == 0)
{
lean_object* v_unused_1065_; lean_object* v_unused_1066_; 
v_unused_1065_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1065_);
v_unused_1066_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1066_);
v___x_1053_ = v_l_957_;
v_isShared_1054_ = v_isSharedCheck_1064_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_v_1051_);
lean_inc(v_k_1050_);
lean_inc(v_size_1049_);
lean_dec(v_l_957_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1064_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v_size_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1059_; 
v_size_1055_ = lean_ctor_get(v_r_1048_, 0);
v___x_1056_ = lean_nat_add(v___x_965_, v_size_1049_);
lean_dec(v_size_1049_);
v___x_1057_ = lean_nat_add(v___x_965_, v_size_1055_);
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 4, v_impl_964_);
lean_ctor_set(v___x_1053_, 3, v_r_1048_);
lean_ctor_set(v___x_1053_, 2, v_v_956_);
lean_ctor_set(v___x_1053_, 1, v_k_955_);
lean_ctor_set(v___x_1053_, 0, v___x_1057_);
v___x_1059_ = v___x_1053_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1063_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1063_, 3, v_r_1048_);
lean_ctor_set(v_reuseFailAlloc_1063_, 4, v_impl_964_);
v___x_1059_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1061_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v___x_1059_);
lean_ctor_set(v___x_960_, 3, v_l_1047_);
lean_ctor_set(v___x_960_, 2, v_v_1051_);
lean_ctor_set(v___x_960_, 1, v_k_1050_);
lean_ctor_set(v___x_960_, 0, v___x_1056_);
v___x_1061_ = v___x_960_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1062_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1062_, 3, v_l_1047_);
lean_ctor_set(v_reuseFailAlloc_1062_, 4, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
return v___x_1061_;
}
}
}
}
else
{
lean_object* v_k_1067_; lean_object* v_v_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1079_; 
v_k_1067_ = lean_ctor_get(v_l_957_, 1);
v_v_1068_ = lean_ctor_get(v_l_957_, 2);
v_isSharedCheck_1079_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1079_ == 0)
{
lean_object* v_unused_1080_; lean_object* v_unused_1081_; lean_object* v_unused_1082_; 
v_unused_1080_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1080_);
v_unused_1081_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1081_);
v_unused_1082_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1082_);
v___x_1070_ = v_l_957_;
v_isShared_1071_ = v_isSharedCheck_1079_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_v_1068_);
lean_inc(v_k_1067_);
lean_dec(v_l_957_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1079_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v___x_1072_; lean_object* v___x_1074_; 
v___x_1072_ = lean_unsigned_to_nat(3u);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 3, v_r_1048_);
lean_ctor_set(v___x_1070_, 2, v_v_956_);
lean_ctor_set(v___x_1070_, 1, v_k_955_);
lean_ctor_set(v___x_1070_, 0, v___x_965_);
v___x_1074_ = v___x_1070_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1078_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1078_, 3, v_r_1048_);
lean_ctor_set(v_reuseFailAlloc_1078_, 4, v_r_1048_);
v___x_1074_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
lean_object* v___x_1076_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v___x_1074_);
lean_ctor_set(v___x_960_, 3, v_l_1047_);
lean_ctor_set(v___x_960_, 2, v_v_1068_);
lean_ctor_set(v___x_960_, 1, v_k_1067_);
lean_ctor_set(v___x_960_, 0, v___x_1072_);
v___x_1076_ = v___x_960_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v___x_1072_);
lean_ctor_set(v_reuseFailAlloc_1077_, 1, v_k_1067_);
lean_ctor_set(v_reuseFailAlloc_1077_, 2, v_v_1068_);
lean_ctor_set(v_reuseFailAlloc_1077_, 3, v_l_1047_);
lean_ctor_set(v_reuseFailAlloc_1077_, 4, v___x_1074_);
v___x_1076_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
return v___x_1076_;
}
}
}
}
}
else
{
lean_object* v_r_1083_; 
v_r_1083_ = lean_ctor_get(v_l_957_, 4);
lean_inc(v_r_1083_);
if (!lean_is_scalar(v_r_1083_))
{
lean_object* v_k_1084_; lean_object* v_v_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1108_; 
lean_inc(v_l_1047_);
v_k_1084_ = lean_ctor_get(v_l_957_, 1);
v_v_1085_ = lean_ctor_get(v_l_957_, 2);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1108_ == 0)
{
lean_object* v_unused_1109_; lean_object* v_unused_1110_; lean_object* v_unused_1111_; 
v_unused_1109_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1109_);
v_unused_1110_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1110_);
v_unused_1111_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1111_);
v___x_1087_ = v_l_957_;
v_isShared_1088_ = v_isSharedCheck_1108_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_v_1085_);
lean_inc(v_k_1084_);
lean_dec(v_l_957_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1108_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v_k_1089_; lean_object* v_v_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1104_; 
v_k_1089_ = lean_ctor_get(v_r_1083_, 1);
v_v_1090_ = lean_ctor_get(v_r_1083_, 2);
v_isSharedCheck_1104_ = !lean_is_exclusive(v_r_1083_);
if (v_isSharedCheck_1104_ == 0)
{
lean_object* v_unused_1105_; lean_object* v_unused_1106_; lean_object* v_unused_1107_; 
v_unused_1105_ = lean_ctor_get(v_r_1083_, 4);
lean_dec(v_unused_1105_);
v_unused_1106_ = lean_ctor_get(v_r_1083_, 3);
lean_dec(v_unused_1106_);
v_unused_1107_ = lean_ctor_get(v_r_1083_, 0);
lean_dec(v_unused_1107_);
v___x_1092_ = v_r_1083_;
v_isShared_1093_ = v_isSharedCheck_1104_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_v_1090_);
lean_inc(v_k_1089_);
lean_dec(v_r_1083_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1104_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1094_; lean_object* v___x_1096_; 
v___x_1094_ = lean_unsigned_to_nat(3u);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 4, v_l_1047_);
lean_ctor_set(v___x_1092_, 3, v_l_1047_);
lean_ctor_set(v___x_1092_, 2, v_v_1085_);
lean_ctor_set(v___x_1092_, 1, v_k_1084_);
lean_ctor_set(v___x_1092_, 0, v___x_965_);
v___x_1096_ = v___x_1092_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v_k_1084_);
lean_ctor_set(v_reuseFailAlloc_1103_, 2, v_v_1085_);
lean_ctor_set(v_reuseFailAlloc_1103_, 3, v_l_1047_);
lean_ctor_set(v_reuseFailAlloc_1103_, 4, v_l_1047_);
v___x_1096_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
lean_object* v___x_1098_; 
if (v_isShared_1088_ == 0)
{
lean_ctor_set(v___x_1087_, 4, v_l_1047_);
lean_ctor_set(v___x_1087_, 2, v_v_956_);
lean_ctor_set(v___x_1087_, 1, v_k_955_);
lean_ctor_set(v___x_1087_, 0, v___x_965_);
v___x_1098_ = v___x_1087_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1102_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1102_, 3, v_l_1047_);
lean_ctor_set(v_reuseFailAlloc_1102_, 4, v_l_1047_);
v___x_1098_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_object* v___x_1100_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v___x_1098_);
lean_ctor_set(v___x_960_, 3, v___x_1096_);
lean_ctor_set(v___x_960_, 2, v_v_1090_);
lean_ctor_set(v___x_960_, 1, v_k_1089_);
lean_ctor_set(v___x_960_, 0, v___x_1094_);
v___x_1100_ = v___x_960_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v___x_1094_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_k_1089_);
lean_ctor_set(v_reuseFailAlloc_1101_, 2, v_v_1090_);
lean_ctor_set(v_reuseFailAlloc_1101_, 3, v___x_1096_);
lean_ctor_set(v_reuseFailAlloc_1101_, 4, v___x_1098_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
return v___x_1100_;
}
}
}
}
}
}
else
{
lean_object* v___x_1112_; lean_object* v___x_1114_; 
v___x_1112_ = lean_unsigned_to_nat(2u);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_r_1083_);
lean_ctor_set(v___x_960_, 0, v___x_1112_);
v___x_1114_ = v___x_960_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v___x_1112_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1115_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1115_, 3, v_l_957_);
lean_ctor_set(v_reuseFailAlloc_1115_, 4, v_r_1083_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
return v___x_1114_;
}
}
}
}
else
{
lean_object* v___x_1117_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_l_957_);
lean_ctor_set(v___x_960_, 0, v___x_965_);
v___x_1117_ = v___x_960_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1118_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1118_, 3, v_l_957_);
lean_ctor_set(v_reuseFailAlloc_1118_, 4, v_l_957_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
}
}
else
{
lean_del_object(v___x_960_);
lean_dec(v_v_956_);
lean_dec(v_k_955_);
if (!lean_is_scalar(v_l_957_))
{
if (!lean_is_scalar(v_r_958_))
{
lean_object* v_size_1119_; lean_object* v_k_1120_; lean_object* v_v_1121_; lean_object* v_l_1122_; lean_object* v_r_1123_; lean_object* v_size_1124_; lean_object* v_k_1125_; lean_object* v_v_1126_; lean_object* v_l_1127_; lean_object* v_r_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; 
v_size_1119_ = lean_ctor_get(v_l_957_, 0);
v_k_1120_ = lean_ctor_get(v_l_957_, 1);
v_v_1121_ = lean_ctor_get(v_l_957_, 2);
v_l_1122_ = lean_ctor_get(v_l_957_, 3);
v_r_1123_ = lean_ctor_get(v_l_957_, 4);
lean_inc(v_r_1123_);
v_size_1124_ = lean_ctor_get(v_r_958_, 0);
v_k_1125_ = lean_ctor_get(v_r_958_, 1);
v_v_1126_ = lean_ctor_get(v_r_958_, 2);
v_l_1127_ = lean_ctor_get(v_r_958_, 3);
lean_inc(v_l_1127_);
v_r_1128_ = lean_ctor_get(v_r_958_, 4);
v___x_1129_ = lean_unsigned_to_nat(1u);
v___x_1130_ = lean_nat_dec_lt(v_size_1119_, v_size_1124_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1266_; 
lean_inc(v_l_1122_);
lean_inc(v_v_1121_);
lean_inc(v_k_1120_);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1266_ == 0)
{
lean_object* v_unused_1267_; lean_object* v_unused_1268_; lean_object* v_unused_1269_; lean_object* v_unused_1270_; lean_object* v_unused_1271_; 
v_unused_1267_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1267_);
v_unused_1268_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1268_);
v_unused_1269_ = lean_ctor_get(v_l_957_, 2);
lean_dec(v_unused_1269_);
v_unused_1270_ = lean_ctor_get(v_l_957_, 1);
lean_dec(v_unused_1270_);
v_unused_1271_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1271_);
v___x_1132_ = v_l_957_;
v_isShared_1133_ = v_isSharedCheck_1266_;
goto v_resetjp_1131_;
}
else
{
lean_dec(v_l_957_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1266_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1134_; lean_object* v_tree_1135_; 
v___x_1134_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1120_, v_v_1121_, v_l_1122_, v_r_1123_);
v_tree_1135_ = lean_ctor_get(v___x_1134_, 2);
if (!lean_is_scalar(v_tree_1135_))
{
lean_object* v_k_1136_; lean_object* v_v_1137_; lean_object* v_size_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
lean_inc_ref(v_tree_1135_);
v_k_1136_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_k_1136_);
v_v_1137_ = lean_ctor_get(v___x_1134_, 1);
lean_inc(v_v_1137_);
lean_dec_ref(v___x_1134_);
v_size_1138_ = lean_ctor_get(v_tree_1135_, 0);
v___x_1139_ = lean_unsigned_to_nat(3u);
v___x_1140_ = lean_nat_mul(v___x_1139_, v_size_1138_);
v___x_1141_ = lean_nat_dec_lt(v___x_1140_, v_size_1124_);
lean_dec(v___x_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1145_; 
lean_dec(v_l_1127_);
v___x_1142_ = lean_nat_add(v___x_1129_, v_size_1138_);
v___x_1143_ = lean_nat_add(v___x_1142_, v_size_1124_);
lean_dec(v___x_1142_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_958_);
lean_ctor_set(v___x_1132_, 3, v_tree_1135_);
lean_ctor_set(v___x_1132_, 2, v_v_1137_);
lean_ctor_set(v___x_1132_, 1, v_k_1136_);
lean_ctor_set(v___x_1132_, 0, v___x_1143_);
v___x_1145_ = v___x_1132_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___x_1143_);
lean_ctor_set(v_reuseFailAlloc_1146_, 1, v_k_1136_);
lean_ctor_set(v_reuseFailAlloc_1146_, 2, v_v_1137_);
lean_ctor_set(v_reuseFailAlloc_1146_, 3, v_tree_1135_);
lean_ctor_set(v_reuseFailAlloc_1146_, 4, v_r_958_);
v___x_1145_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
return v___x_1145_;
}
}
else
{
lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1201_; 
lean_inc(v_r_1128_);
lean_inc(v_v_1126_);
lean_inc(v_k_1125_);
lean_inc(v_size_1124_);
v_isSharedCheck_1201_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1201_ == 0)
{
lean_object* v_unused_1202_; lean_object* v_unused_1203_; lean_object* v_unused_1204_; lean_object* v_unused_1205_; lean_object* v_unused_1206_; 
v_unused_1202_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1202_);
v_unused_1203_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1203_);
v_unused_1204_ = lean_ctor_get(v_r_958_, 2);
lean_dec(v_unused_1204_);
v_unused_1205_ = lean_ctor_get(v_r_958_, 1);
lean_dec(v_unused_1205_);
v_unused_1206_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_1206_);
v___x_1148_ = v_r_958_;
v_isShared_1149_ = v_isSharedCheck_1201_;
goto v_resetjp_1147_;
}
else
{
lean_dec(v_r_958_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1201_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v_size_1150_; lean_object* v_k_1151_; lean_object* v_v_1152_; lean_object* v_l_1153_; lean_object* v_r_1154_; lean_object* v_size_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; uint8_t v___x_1158_; 
v_size_1150_ = lean_ctor_get(v_l_1127_, 0);
v_k_1151_ = lean_ctor_get(v_l_1127_, 1);
v_v_1152_ = lean_ctor_get(v_l_1127_, 2);
v_l_1153_ = lean_ctor_get(v_l_1127_, 3);
v_r_1154_ = lean_ctor_get(v_l_1127_, 4);
v_size_1155_ = lean_ctor_get(v_r_1128_, 0);
v___x_1156_ = lean_unsigned_to_nat(2u);
v___x_1157_ = lean_nat_mul(v___x_1156_, v_size_1155_);
v___x_1158_ = lean_nat_dec_lt(v_size_1150_, v___x_1157_);
lean_dec(v___x_1157_);
if (v___x_1158_ == 0)
{
lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1186_; 
lean_inc(v_r_1154_);
lean_inc(v_l_1153_);
lean_inc(v_v_1152_);
lean_inc(v_k_1151_);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_l_1127_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; lean_object* v_unused_1188_; lean_object* v_unused_1189_; lean_object* v_unused_1190_; lean_object* v_unused_1191_; 
v_unused_1187_ = lean_ctor_get(v_l_1127_, 4);
lean_dec(v_unused_1187_);
v_unused_1188_ = lean_ctor_get(v_l_1127_, 3);
lean_dec(v_unused_1188_);
v_unused_1189_ = lean_ctor_get(v_l_1127_, 2);
lean_dec(v_unused_1189_);
v_unused_1190_ = lean_ctor_get(v_l_1127_, 1);
lean_dec(v_unused_1190_);
v_unused_1191_ = lean_ctor_get(v_l_1127_, 0);
lean_dec(v_unused_1191_);
v___x_1160_ = v_l_1127_;
v_isShared_1161_ = v_isSharedCheck_1186_;
goto v_resetjp_1159_;
}
else
{
lean_dec(v_l_1127_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1186_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___y_1167_; lean_object* v___y_1176_; 
v___x_1162_ = lean_nat_add(v___x_1129_, v_size_1138_);
v___x_1163_ = lean_nat_add(v___x_1162_, v_size_1124_);
lean_dec(v_size_1124_);
if (!lean_is_scalar(v_l_1153_))
{
lean_object* v_size_1184_; 
v_size_1184_ = lean_ctor_get(v_l_1153_, 0);
lean_inc(v_size_1184_);
v___y_1176_ = v_size_1184_;
goto v___jp_1175_;
}
else
{
lean_object* v___x_1185_; 
v___x_1185_ = lean_unsigned_to_nat(0u);
v___y_1176_ = v___x_1185_;
goto v___jp_1175_;
}
v___jp_1164_:
{
lean_object* v___x_1168_; lean_object* v___x_1170_; 
v___x_1168_ = lean_nat_add(v___y_1165_, v___y_1167_);
lean_dec(v___y_1167_);
lean_dec(v___y_1165_);
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 4, v_r_1128_);
lean_ctor_set(v___x_1160_, 3, v_r_1154_);
lean_ctor_set(v___x_1160_, 2, v_v_1126_);
lean_ctor_set(v___x_1160_, 1, v_k_1125_);
lean_ctor_set(v___x_1160_, 0, v___x_1168_);
v___x_1170_ = v___x_1160_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v___x_1168_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1174_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1174_, 3, v_r_1154_);
lean_ctor_set(v_reuseFailAlloc_1174_, 4, v_r_1128_);
v___x_1170_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
lean_object* v___x_1172_; 
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 4, v___x_1170_);
lean_ctor_set(v___x_1148_, 3, v___y_1166_);
lean_ctor_set(v___x_1148_, 2, v_v_1152_);
lean_ctor_set(v___x_1148_, 1, v_k_1151_);
lean_ctor_set(v___x_1148_, 0, v___x_1163_);
v___x_1172_ = v___x_1148_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v___x_1163_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v_k_1151_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v_v_1152_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v___y_1166_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v___x_1170_);
v___x_1172_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
return v___x_1172_;
}
}
}
v___jp_1175_:
{
lean_object* v___x_1177_; lean_object* v___x_1179_; 
v___x_1177_ = lean_nat_add(v___x_1162_, v___y_1176_);
lean_dec(v___y_1176_);
lean_dec(v___x_1162_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_l_1153_);
lean_ctor_set(v___x_1132_, 3, v_tree_1135_);
lean_ctor_set(v___x_1132_, 2, v_v_1137_);
lean_ctor_set(v___x_1132_, 1, v_k_1136_);
lean_ctor_set(v___x_1132_, 0, v___x_1177_);
v___x_1179_ = v___x_1132_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1177_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_k_1136_);
lean_ctor_set(v_reuseFailAlloc_1183_, 2, v_v_1137_);
lean_ctor_set(v_reuseFailAlloc_1183_, 3, v_tree_1135_);
lean_ctor_set(v_reuseFailAlloc_1183_, 4, v_l_1153_);
v___x_1179_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_nat_add(v___x_1129_, v_size_1155_);
if (!lean_is_scalar(v_r_1154_))
{
lean_object* v_size_1181_; 
v_size_1181_ = lean_ctor_get(v_r_1154_, 0);
lean_inc(v_size_1181_);
v___y_1165_ = v___x_1180_;
v___y_1166_ = v___x_1179_;
v___y_1167_ = v_size_1181_;
goto v___jp_1164_;
}
else
{
lean_object* v___x_1182_; 
v___x_1182_ = lean_unsigned_to_nat(0u);
v___y_1165_ = v___x_1180_;
v___y_1166_ = v___x_1179_;
v___y_1167_ = v___x_1182_;
goto v___jp_1164_;
}
}
}
}
}
else
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1196_; 
v___x_1192_ = lean_nat_add(v___x_1129_, v_size_1138_);
v___x_1193_ = lean_nat_add(v___x_1192_, v_size_1124_);
lean_dec(v_size_1124_);
v___x_1194_ = lean_nat_add(v___x_1192_, v_size_1150_);
lean_dec(v___x_1192_);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 4, v_l_1127_);
lean_ctor_set(v___x_1148_, 3, v_tree_1135_);
lean_ctor_set(v___x_1148_, 2, v_v_1137_);
lean_ctor_set(v___x_1148_, 1, v_k_1136_);
lean_ctor_set(v___x_1148_, 0, v___x_1194_);
v___x_1196_ = v___x_1148_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1200_, 1, v_k_1136_);
lean_ctor_set(v_reuseFailAlloc_1200_, 2, v_v_1137_);
lean_ctor_set(v_reuseFailAlloc_1200_, 3, v_tree_1135_);
lean_ctor_set(v_reuseFailAlloc_1200_, 4, v_l_1127_);
v___x_1196_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
lean_object* v___x_1198_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_1128_);
lean_ctor_set(v___x_1132_, 3, v___x_1196_);
lean_ctor_set(v___x_1132_, 2, v_v_1126_);
lean_ctor_set(v___x_1132_, 1, v_k_1125_);
lean_ctor_set(v___x_1132_, 0, v___x_1193_);
v___x_1198_ = v___x_1132_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1193_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1199_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1199_, 3, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1199_, 4, v_r_1128_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
}
}
else
{
lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1260_; 
lean_inc(v_r_1128_);
lean_inc(v_v_1126_);
lean_inc(v_k_1125_);
lean_inc(v_size_1124_);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1260_ == 0)
{
lean_object* v_unused_1261_; lean_object* v_unused_1262_; lean_object* v_unused_1263_; lean_object* v_unused_1264_; lean_object* v_unused_1265_; 
v_unused_1261_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1261_);
v_unused_1262_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1262_);
v_unused_1263_ = lean_ctor_get(v_r_958_, 2);
lean_dec(v_unused_1263_);
v_unused_1264_ = lean_ctor_get(v_r_958_, 1);
lean_dec(v_unused_1264_);
v_unused_1265_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_1265_);
v___x_1208_ = v_r_958_;
v_isShared_1209_ = v_isSharedCheck_1260_;
goto v_resetjp_1207_;
}
else
{
lean_dec(v_r_958_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1260_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
if (!lean_is_scalar(v_l_1127_))
{
if (!lean_is_scalar(v_r_1128_))
{
lean_object* v_k_1210_; lean_object* v_v_1211_; lean_object* v_size_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1216_; 
lean_inc(v_tree_1135_);
v_k_1210_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_k_1210_);
v_v_1211_ = lean_ctor_get(v___x_1134_, 1);
lean_inc(v_v_1211_);
lean_dec_ref(v___x_1134_);
v_size_1212_ = lean_ctor_get(v_l_1127_, 0);
v___x_1213_ = lean_nat_add(v___x_1129_, v_size_1124_);
lean_dec(v_size_1124_);
v___x_1214_ = lean_nat_add(v___x_1129_, v_size_1212_);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 4, v_l_1127_);
lean_ctor_set(v___x_1208_, 3, v_tree_1135_);
lean_ctor_set(v___x_1208_, 2, v_v_1211_);
lean_ctor_set(v___x_1208_, 1, v_k_1210_);
lean_ctor_set(v___x_1208_, 0, v___x_1214_);
v___x_1216_ = v___x_1208_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1214_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_k_1210_);
lean_ctor_set(v_reuseFailAlloc_1220_, 2, v_v_1211_);
lean_ctor_set(v_reuseFailAlloc_1220_, 3, v_tree_1135_);
lean_ctor_set(v_reuseFailAlloc_1220_, 4, v_l_1127_);
v___x_1216_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1218_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_1128_);
lean_ctor_set(v___x_1132_, 3, v___x_1216_);
lean_ctor_set(v___x_1132_, 2, v_v_1126_);
lean_ctor_set(v___x_1132_, 1, v_k_1125_);
lean_ctor_set(v___x_1132_, 0, v___x_1213_);
v___x_1218_ = v___x_1132_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1219_, 3, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1219_, 4, v_r_1128_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
return v___x_1218_;
}
}
}
else
{
lean_object* v_k_1221_; lean_object* v_v_1222_; lean_object* v_k_1223_; lean_object* v_v_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1238_; 
lean_dec(v_size_1124_);
v_k_1221_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_k_1221_);
v_v_1222_ = lean_ctor_get(v___x_1134_, 1);
lean_inc(v_v_1222_);
lean_dec_ref(v___x_1134_);
v_k_1223_ = lean_ctor_get(v_l_1127_, 1);
v_v_1224_ = lean_ctor_get(v_l_1127_, 2);
v_isSharedCheck_1238_ = !lean_is_exclusive(v_l_1127_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; lean_object* v_unused_1240_; lean_object* v_unused_1241_; 
v_unused_1239_ = lean_ctor_get(v_l_1127_, 4);
lean_dec(v_unused_1239_);
v_unused_1240_ = lean_ctor_get(v_l_1127_, 3);
lean_dec(v_unused_1240_);
v_unused_1241_ = lean_ctor_get(v_l_1127_, 0);
lean_dec(v_unused_1241_);
v___x_1226_ = v_l_1127_;
v_isShared_1227_ = v_isSharedCheck_1238_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_v_1224_);
lean_inc(v_k_1223_);
lean_dec(v_l_1127_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1238_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1228_; lean_object* v___x_1230_; 
v___x_1228_ = lean_unsigned_to_nat(3u);
if (v_isShared_1227_ == 0)
{
lean_ctor_set(v___x_1226_, 4, v_r_1128_);
lean_ctor_set(v___x_1226_, 3, v_r_1128_);
lean_ctor_set(v___x_1226_, 2, v_v_1222_);
lean_ctor_set(v___x_1226_, 1, v_k_1221_);
lean_ctor_set(v___x_1226_, 0, v___x_1129_);
v___x_1230_ = v___x_1226_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_k_1221_);
lean_ctor_set(v_reuseFailAlloc_1237_, 2, v_v_1222_);
lean_ctor_set(v_reuseFailAlloc_1237_, 3, v_r_1128_);
lean_ctor_set(v_reuseFailAlloc_1237_, 4, v_r_1128_);
v___x_1230_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
lean_object* v___x_1232_; 
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 3, v_r_1128_);
lean_ctor_set(v___x_1208_, 0, v___x_1129_);
v___x_1232_ = v___x_1208_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_r_1128_);
lean_ctor_set(v_reuseFailAlloc_1236_, 4, v_r_1128_);
v___x_1232_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1234_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v___x_1232_);
lean_ctor_set(v___x_1132_, 3, v___x_1230_);
lean_ctor_set(v___x_1132_, 2, v_v_1224_);
lean_ctor_set(v___x_1132_, 1, v_k_1223_);
lean_ctor_set(v___x_1132_, 0, v___x_1228_);
v___x_1234_ = v___x_1132_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_k_1223_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_v_1224_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1235_, 4, v___x_1232_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1128_))
{
lean_object* v_k_1242_; lean_object* v_v_1243_; lean_object* v___x_1244_; lean_object* v___x_1246_; 
lean_dec(v_size_1124_);
v_k_1242_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_k_1242_);
v_v_1243_ = lean_ctor_get(v___x_1134_, 1);
lean_inc(v_v_1243_);
lean_dec_ref(v___x_1134_);
v___x_1244_ = lean_unsigned_to_nat(3u);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 4, v_l_1127_);
lean_ctor_set(v___x_1208_, 2, v_v_1243_);
lean_ctor_set(v___x_1208_, 1, v_k_1242_);
lean_ctor_set(v___x_1208_, 0, v___x_1129_);
v___x_1246_ = v___x_1208_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_k_1242_);
lean_ctor_set(v_reuseFailAlloc_1250_, 2, v_v_1243_);
lean_ctor_set(v_reuseFailAlloc_1250_, 3, v_l_1127_);
lean_ctor_set(v_reuseFailAlloc_1250_, 4, v_l_1127_);
v___x_1246_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1248_; 
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v_r_1128_);
lean_ctor_set(v___x_1132_, 3, v___x_1246_);
lean_ctor_set(v___x_1132_, 2, v_v_1126_);
lean_ctor_set(v___x_1132_, 1, v_k_1125_);
lean_ctor_set(v___x_1132_, 0, v___x_1244_);
v___x_1248_ = v___x_1132_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1244_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v___x_1246_);
lean_ctor_set(v_reuseFailAlloc_1249_, 4, v_r_1128_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
return v___x_1248_;
}
}
}
else
{
lean_object* v_k_1251_; lean_object* v_v_1252_; lean_object* v___x_1254_; 
v_k_1251_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_k_1251_);
v_v_1252_ = lean_ctor_get(v___x_1134_, 1);
lean_inc(v_v_1252_);
lean_dec_ref(v___x_1134_);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 3, v_r_1128_);
v___x_1254_ = v___x_1208_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_size_1124_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1259_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1259_, 3, v_r_1128_);
lean_ctor_set(v_reuseFailAlloc_1259_, 4, v_r_1128_);
v___x_1254_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1255_; lean_object* v___x_1257_; 
v___x_1255_ = lean_unsigned_to_nat(2u);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 4, v___x_1254_);
lean_ctor_set(v___x_1132_, 3, v_r_1128_);
lean_ctor_set(v___x_1132_, 2, v_v_1252_);
lean_ctor_set(v___x_1132_, 1, v_k_1251_);
lean_ctor_set(v___x_1132_, 0, v___x_1255_);
v___x_1257_ = v___x_1132_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1255_);
lean_ctor_set(v_reuseFailAlloc_1258_, 1, v_k_1251_);
lean_ctor_set(v_reuseFailAlloc_1258_, 2, v_v_1252_);
lean_ctor_set(v_reuseFailAlloc_1258_, 3, v_r_1128_);
lean_ctor_set(v_reuseFailAlloc_1258_, 4, v___x_1254_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
return v___x_1257_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1415_; 
lean_inc(v_r_1128_);
lean_inc(v_v_1126_);
lean_inc(v_k_1125_);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1415_ == 0)
{
lean_object* v_unused_1416_; lean_object* v_unused_1417_; lean_object* v_unused_1418_; lean_object* v_unused_1419_; lean_object* v_unused_1420_; 
v_unused_1416_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1416_);
v_unused_1417_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1417_);
v_unused_1418_ = lean_ctor_get(v_r_958_, 2);
lean_dec(v_unused_1418_);
v_unused_1419_ = lean_ctor_get(v_r_958_, 1);
lean_dec(v_unused_1419_);
v_unused_1420_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_1420_);
v___x_1273_ = v_r_958_;
v_isShared_1274_ = v_isSharedCheck_1415_;
goto v_resetjp_1272_;
}
else
{
lean_dec(v_r_958_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1415_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1275_; lean_object* v_tree_1276_; 
v___x_1275_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1125_, v_v_1126_, v_l_1127_, v_r_1128_);
v_tree_1276_ = lean_ctor_get(v___x_1275_, 2);
if (!lean_is_scalar(v_tree_1276_))
{
lean_object* v_k_1277_; lean_object* v_v_1278_; lean_object* v_size_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; uint8_t v___x_1282_; 
lean_inc_ref(v_tree_1276_);
v_k_1277_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_k_1277_);
v_v_1278_ = lean_ctor_get(v___x_1275_, 1);
lean_inc(v_v_1278_);
lean_dec_ref(v___x_1275_);
v_size_1279_ = lean_ctor_get(v_tree_1276_, 0);
v___x_1280_ = lean_unsigned_to_nat(3u);
v___x_1281_ = lean_nat_mul(v___x_1280_, v_size_1279_);
v___x_1282_ = lean_nat_dec_lt(v___x_1281_, v_size_1119_);
lean_dec(v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1286_; 
lean_dec(v_r_1123_);
v___x_1283_ = lean_nat_add(v___x_1129_, v_size_1119_);
v___x_1284_ = lean_nat_add(v___x_1283_, v_size_1279_);
lean_dec(v___x_1283_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v_tree_1276_);
lean_ctor_set(v___x_1273_, 3, v_l_957_);
lean_ctor_set(v___x_1273_, 2, v_v_1278_);
lean_ctor_set(v___x_1273_, 1, v_k_1277_);
lean_ctor_set(v___x_1273_, 0, v___x_1284_);
v___x_1286_ = v___x_1273_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v___x_1284_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v_k_1277_);
lean_ctor_set(v_reuseFailAlloc_1287_, 2, v_v_1278_);
lean_ctor_set(v_reuseFailAlloc_1287_, 3, v_l_957_);
lean_ctor_set(v_reuseFailAlloc_1287_, 4, v_tree_1276_);
v___x_1286_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
return v___x_1286_;
}
}
else
{
lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1344_; 
lean_inc(v_l_1122_);
lean_inc(v_v_1121_);
lean_inc(v_k_1120_);
lean_inc(v_size_1119_);
v_isSharedCheck_1344_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1344_ == 0)
{
lean_object* v_unused_1345_; lean_object* v_unused_1346_; lean_object* v_unused_1347_; lean_object* v_unused_1348_; lean_object* v_unused_1349_; 
v_unused_1345_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1345_);
v_unused_1346_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1346_);
v_unused_1347_ = lean_ctor_get(v_l_957_, 2);
lean_dec(v_unused_1347_);
v_unused_1348_ = lean_ctor_get(v_l_957_, 1);
lean_dec(v_unused_1348_);
v_unused_1349_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1349_);
v___x_1289_ = v_l_957_;
v_isShared_1290_ = v_isSharedCheck_1344_;
goto v_resetjp_1288_;
}
else
{
lean_dec(v_l_957_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1344_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v_size_1291_; lean_object* v_size_1292_; lean_object* v_k_1293_; lean_object* v_v_1294_; lean_object* v_l_1295_; lean_object* v_r_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; 
v_size_1291_ = lean_ctor_get(v_l_1122_, 0);
v_size_1292_ = lean_ctor_get(v_r_1123_, 0);
v_k_1293_ = lean_ctor_get(v_r_1123_, 1);
v_v_1294_ = lean_ctor_get(v_r_1123_, 2);
v_l_1295_ = lean_ctor_get(v_r_1123_, 3);
v_r_1296_ = lean_ctor_get(v_r_1123_, 4);
v___x_1297_ = lean_unsigned_to_nat(2u);
v___x_1298_ = lean_nat_mul(v___x_1297_, v_size_1291_);
v___x_1299_ = lean_nat_dec_lt(v_size_1292_, v___x_1298_);
lean_dec(v___x_1298_);
if (v___x_1299_ == 0)
{
lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1328_; 
lean_inc(v_r_1296_);
lean_inc(v_l_1295_);
lean_inc(v_v_1294_);
lean_inc(v_k_1293_);
v_isSharedCheck_1328_ = !lean_is_exclusive(v_r_1123_);
if (v_isSharedCheck_1328_ == 0)
{
lean_object* v_unused_1329_; lean_object* v_unused_1330_; lean_object* v_unused_1331_; lean_object* v_unused_1332_; lean_object* v_unused_1333_; 
v_unused_1329_ = lean_ctor_get(v_r_1123_, 4);
lean_dec(v_unused_1329_);
v_unused_1330_ = lean_ctor_get(v_r_1123_, 3);
lean_dec(v_unused_1330_);
v_unused_1331_ = lean_ctor_get(v_r_1123_, 2);
lean_dec(v_unused_1331_);
v_unused_1332_ = lean_ctor_get(v_r_1123_, 1);
lean_dec(v_unused_1332_);
v_unused_1333_ = lean_ctor_get(v_r_1123_, 0);
lean_dec(v_unused_1333_);
v___x_1301_ = v_r_1123_;
v_isShared_1302_ = v_isSharedCheck_1328_;
goto v_resetjp_1300_;
}
else
{
lean_dec(v_r_1123_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1328_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___x_1316_; lean_object* v___y_1318_; 
v___x_1303_ = lean_nat_add(v___x_1129_, v_size_1119_);
lean_dec(v_size_1119_);
v___x_1304_ = lean_nat_add(v___x_1303_, v_size_1279_);
lean_dec(v___x_1303_);
v___x_1316_ = lean_nat_add(v___x_1129_, v_size_1291_);
if (!lean_is_scalar(v_l_1295_))
{
lean_object* v_size_1326_; 
v_size_1326_ = lean_ctor_get(v_l_1295_, 0);
lean_inc(v_size_1326_);
v___y_1318_ = v_size_1326_;
goto v___jp_1317_;
}
else
{
lean_object* v___x_1327_; 
v___x_1327_ = lean_unsigned_to_nat(0u);
v___y_1318_ = v___x_1327_;
goto v___jp_1317_;
}
v___jp_1305_:
{
lean_object* v___x_1309_; lean_object* v___x_1311_; 
v___x_1309_ = lean_nat_add(v___y_1306_, v___y_1308_);
lean_dec(v___y_1308_);
lean_dec(v___y_1306_);
if (v_isShared_1302_ == 0)
{
lean_ctor_set(v___x_1301_, 4, v_tree_1276_);
lean_ctor_set(v___x_1301_, 3, v_r_1296_);
lean_ctor_set(v___x_1301_, 2, v_v_1278_);
lean_ctor_set(v___x_1301_, 1, v_k_1277_);
lean_ctor_set(v___x_1301_, 0, v___x_1309_);
v___x_1311_ = v___x_1301_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1309_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v_k_1277_);
lean_ctor_set(v_reuseFailAlloc_1315_, 2, v_v_1278_);
lean_ctor_set(v_reuseFailAlloc_1315_, 3, v_r_1296_);
lean_ctor_set(v_reuseFailAlloc_1315_, 4, v_tree_1276_);
v___x_1311_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
lean_object* v___x_1313_; 
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v___x_1311_);
lean_ctor_set(v___x_1273_, 3, v___y_1307_);
lean_ctor_set(v___x_1273_, 2, v_v_1294_);
lean_ctor_set(v___x_1273_, 1, v_k_1293_);
lean_ctor_set(v___x_1273_, 0, v___x_1304_);
v___x_1313_ = v___x_1273_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_k_1293_);
lean_ctor_set(v_reuseFailAlloc_1314_, 2, v_v_1294_);
lean_ctor_set(v_reuseFailAlloc_1314_, 3, v___y_1307_);
lean_ctor_set(v_reuseFailAlloc_1314_, 4, v___x_1311_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
v___jp_1317_:
{
lean_object* v___x_1319_; lean_object* v___x_1321_; 
v___x_1319_ = lean_nat_add(v___x_1316_, v___y_1318_);
lean_dec(v___y_1318_);
lean_dec(v___x_1316_);
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 4, v_l_1295_);
lean_ctor_set(v___x_1289_, 0, v___x_1319_);
v___x_1321_ = v___x_1289_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1319_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v_k_1120_);
lean_ctor_set(v_reuseFailAlloc_1325_, 2, v_v_1121_);
lean_ctor_set(v_reuseFailAlloc_1325_, 3, v_l_1122_);
lean_ctor_set(v_reuseFailAlloc_1325_, 4, v_l_1295_);
v___x_1321_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
lean_object* v___x_1322_; 
v___x_1322_ = lean_nat_add(v___x_1129_, v_size_1279_);
if (!lean_is_scalar(v_r_1296_))
{
lean_object* v_size_1323_; 
v_size_1323_ = lean_ctor_get(v_r_1296_, 0);
lean_inc(v_size_1323_);
v___y_1306_ = v___x_1322_;
v___y_1307_ = v___x_1321_;
v___y_1308_ = v_size_1323_;
goto v___jp_1305_;
}
else
{
lean_object* v___x_1324_; 
v___x_1324_ = lean_unsigned_to_nat(0u);
v___y_1306_ = v___x_1322_;
v___y_1307_ = v___x_1321_;
v___y_1308_ = v___x_1324_;
goto v___jp_1305_;
}
}
}
}
}
else
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1339_; 
v___x_1334_ = lean_nat_add(v___x_1129_, v_size_1119_);
lean_dec(v_size_1119_);
v___x_1335_ = lean_nat_add(v___x_1334_, v_size_1279_);
lean_dec(v___x_1334_);
v___x_1336_ = lean_nat_add(v___x_1129_, v_size_1279_);
v___x_1337_ = lean_nat_add(v___x_1336_, v_size_1292_);
lean_dec(v___x_1336_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v_tree_1276_);
lean_ctor_set(v___x_1273_, 3, v_r_1123_);
lean_ctor_set(v___x_1273_, 2, v_v_1278_);
lean_ctor_set(v___x_1273_, 1, v_k_1277_);
lean_ctor_set(v___x_1273_, 0, v___x_1337_);
v___x_1339_ = v___x_1273_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v___x_1337_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_k_1277_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_v_1278_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v_r_1123_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v_tree_1276_);
v___x_1339_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
lean_object* v___x_1341_; 
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 4, v___x_1339_);
lean_ctor_set(v___x_1289_, 0, v___x_1335_);
v___x_1341_ = v___x_1289_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1335_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_k_1120_);
lean_ctor_set(v_reuseFailAlloc_1342_, 2, v_v_1121_);
lean_ctor_set(v_reuseFailAlloc_1342_, 3, v_l_1122_);
lean_ctor_set(v_reuseFailAlloc_1342_, 4, v___x_1339_);
v___x_1341_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
return v___x_1341_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1122_))
{
lean_object* v___x_1351_; uint8_t v_isShared_1352_; uint8_t v_isSharedCheck_1373_; 
lean_inc_ref(v_l_1122_);
lean_inc(v_v_1121_);
lean_inc(v_k_1120_);
lean_inc(v_size_1119_);
v_isSharedCheck_1373_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1373_ == 0)
{
lean_object* v_unused_1374_; lean_object* v_unused_1375_; lean_object* v_unused_1376_; lean_object* v_unused_1377_; lean_object* v_unused_1378_; 
v_unused_1374_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1374_);
v_unused_1375_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1375_);
v_unused_1376_ = lean_ctor_get(v_l_957_, 2);
lean_dec(v_unused_1376_);
v_unused_1377_ = lean_ctor_get(v_l_957_, 1);
lean_dec(v_unused_1377_);
v_unused_1378_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1378_);
v___x_1351_ = v_l_957_;
v_isShared_1352_ = v_isSharedCheck_1373_;
goto v_resetjp_1350_;
}
else
{
lean_dec(v_l_957_);
v___x_1351_ = lean_box(0);
v_isShared_1352_ = v_isSharedCheck_1373_;
goto v_resetjp_1350_;
}
v_resetjp_1350_:
{
if (!lean_is_scalar(v_r_1123_))
{
lean_object* v_k_1353_; lean_object* v_v_1354_; lean_object* v_size_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1359_; 
lean_inc(v_tree_1276_);
v_k_1353_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_k_1353_);
v_v_1354_ = lean_ctor_get(v___x_1275_, 1);
lean_inc(v_v_1354_);
lean_dec_ref(v___x_1275_);
v_size_1355_ = lean_ctor_get(v_r_1123_, 0);
v___x_1356_ = lean_nat_add(v___x_1129_, v_size_1119_);
lean_dec(v_size_1119_);
v___x_1357_ = lean_nat_add(v___x_1129_, v_size_1355_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v_tree_1276_);
lean_ctor_set(v___x_1273_, 3, v_r_1123_);
lean_ctor_set(v___x_1273_, 2, v_v_1354_);
lean_ctor_set(v___x_1273_, 1, v_k_1353_);
lean_ctor_set(v___x_1273_, 0, v___x_1357_);
v___x_1359_ = v___x_1273_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1357_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_k_1353_);
lean_ctor_set(v_reuseFailAlloc_1363_, 2, v_v_1354_);
lean_ctor_set(v_reuseFailAlloc_1363_, 3, v_r_1123_);
lean_ctor_set(v_reuseFailAlloc_1363_, 4, v_tree_1276_);
v___x_1359_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1361_; 
if (v_isShared_1352_ == 0)
{
lean_ctor_set(v___x_1351_, 4, v___x_1359_);
lean_ctor_set(v___x_1351_, 0, v___x_1356_);
v___x_1361_ = v___x_1351_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v___x_1356_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_k_1120_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v_v_1121_);
lean_ctor_set(v_reuseFailAlloc_1362_, 3, v_l_1122_);
lean_ctor_set(v_reuseFailAlloc_1362_, 4, v___x_1359_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
}
}
}
else
{
lean_object* v_k_1364_; lean_object* v_v_1365_; lean_object* v___x_1366_; lean_object* v___x_1368_; 
lean_dec(v_size_1119_);
v_k_1364_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_k_1364_);
v_v_1365_ = lean_ctor_get(v___x_1275_, 1);
lean_inc(v_v_1365_);
lean_dec_ref(v___x_1275_);
v___x_1366_ = lean_unsigned_to_nat(3u);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v_r_1123_);
lean_ctor_set(v___x_1273_, 3, v_r_1123_);
lean_ctor_set(v___x_1273_, 2, v_v_1365_);
lean_ctor_set(v___x_1273_, 1, v_k_1364_);
lean_ctor_set(v___x_1273_, 0, v___x_1129_);
v___x_1368_ = v___x_1273_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_k_1364_);
lean_ctor_set(v_reuseFailAlloc_1372_, 2, v_v_1365_);
lean_ctor_set(v_reuseFailAlloc_1372_, 3, v_r_1123_);
lean_ctor_set(v_reuseFailAlloc_1372_, 4, v_r_1123_);
v___x_1368_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1370_; 
if (v_isShared_1352_ == 0)
{
lean_ctor_set(v___x_1351_, 4, v___x_1368_);
lean_ctor_set(v___x_1351_, 0, v___x_1366_);
v___x_1370_ = v___x_1351_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v_k_1120_);
lean_ctor_set(v_reuseFailAlloc_1371_, 2, v_v_1121_);
lean_ctor_set(v_reuseFailAlloc_1371_, 3, v_l_1122_);
lean_ctor_set(v_reuseFailAlloc_1371_, 4, v___x_1368_);
v___x_1370_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
return v___x_1370_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1123_))
{
lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1403_; 
lean_inc(v_l_1122_);
lean_inc(v_v_1121_);
lean_inc(v_k_1120_);
v_isSharedCheck_1403_ = !lean_is_exclusive(v_l_957_);
if (v_isSharedCheck_1403_ == 0)
{
lean_object* v_unused_1404_; lean_object* v_unused_1405_; lean_object* v_unused_1406_; lean_object* v_unused_1407_; lean_object* v_unused_1408_; 
v_unused_1404_ = lean_ctor_get(v_l_957_, 4);
lean_dec(v_unused_1404_);
v_unused_1405_ = lean_ctor_get(v_l_957_, 3);
lean_dec(v_unused_1405_);
v_unused_1406_ = lean_ctor_get(v_l_957_, 2);
lean_dec(v_unused_1406_);
v_unused_1407_ = lean_ctor_get(v_l_957_, 1);
lean_dec(v_unused_1407_);
v_unused_1408_ = lean_ctor_get(v_l_957_, 0);
lean_dec(v_unused_1408_);
v___x_1380_ = v_l_957_;
v_isShared_1381_ = v_isSharedCheck_1403_;
goto v_resetjp_1379_;
}
else
{
lean_dec(v_l_957_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1403_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v_k_1382_; lean_object* v_v_1383_; lean_object* v_k_1384_; lean_object* v_v_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1399_; 
v_k_1382_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_k_1382_);
v_v_1383_ = lean_ctor_get(v___x_1275_, 1);
lean_inc(v_v_1383_);
lean_dec_ref(v___x_1275_);
v_k_1384_ = lean_ctor_get(v_r_1123_, 1);
v_v_1385_ = lean_ctor_get(v_r_1123_, 2);
v_isSharedCheck_1399_ = !lean_is_exclusive(v_r_1123_);
if (v_isSharedCheck_1399_ == 0)
{
lean_object* v_unused_1400_; lean_object* v_unused_1401_; lean_object* v_unused_1402_; 
v_unused_1400_ = lean_ctor_get(v_r_1123_, 4);
lean_dec(v_unused_1400_);
v_unused_1401_ = lean_ctor_get(v_r_1123_, 3);
lean_dec(v_unused_1401_);
v_unused_1402_ = lean_ctor_get(v_r_1123_, 0);
lean_dec(v_unused_1402_);
v___x_1387_ = v_r_1123_;
v_isShared_1388_ = v_isSharedCheck_1399_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_v_1385_);
lean_inc(v_k_1384_);
lean_dec(v_r_1123_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1399_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1389_; lean_object* v___x_1391_; 
v___x_1389_ = lean_unsigned_to_nat(3u);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 4, v_l_1122_);
lean_ctor_set(v___x_1387_, 3, v_l_1122_);
lean_ctor_set(v___x_1387_, 2, v_v_1121_);
lean_ctor_set(v___x_1387_, 1, v_k_1120_);
lean_ctor_set(v___x_1387_, 0, v___x_1129_);
v___x_1391_ = v___x_1387_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1398_; 
v_reuseFailAlloc_1398_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1398_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1398_, 1, v_k_1120_);
lean_ctor_set(v_reuseFailAlloc_1398_, 2, v_v_1121_);
lean_ctor_set(v_reuseFailAlloc_1398_, 3, v_l_1122_);
lean_ctor_set(v_reuseFailAlloc_1398_, 4, v_l_1122_);
v___x_1391_ = v_reuseFailAlloc_1398_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
lean_object* v___x_1393_; 
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v_l_1122_);
lean_ctor_set(v___x_1273_, 3, v_l_1122_);
lean_ctor_set(v___x_1273_, 2, v_v_1383_);
lean_ctor_set(v___x_1273_, 1, v_k_1382_);
lean_ctor_set(v___x_1273_, 0, v___x_1129_);
v___x_1393_ = v___x_1273_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_k_1382_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_v_1383_);
lean_ctor_set(v_reuseFailAlloc_1397_, 3, v_l_1122_);
lean_ctor_set(v_reuseFailAlloc_1397_, 4, v_l_1122_);
v___x_1393_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1395_; 
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 4, v___x_1393_);
lean_ctor_set(v___x_1380_, 3, v___x_1391_);
lean_ctor_set(v___x_1380_, 2, v_v_1385_);
lean_ctor_set(v___x_1380_, 1, v_k_1384_);
lean_ctor_set(v___x_1380_, 0, v___x_1389_);
v___x_1395_ = v___x_1380_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v___x_1389_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_k_1384_);
lean_ctor_set(v_reuseFailAlloc_1396_, 2, v_v_1385_);
lean_ctor_set(v_reuseFailAlloc_1396_, 3, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1396_, 4, v___x_1393_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
}
}
}
}
else
{
lean_object* v_k_1409_; lean_object* v_v_1410_; lean_object* v___x_1411_; lean_object* v___x_1413_; 
v_k_1409_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_k_1409_);
v_v_1410_ = lean_ctor_get(v___x_1275_, 1);
lean_inc(v_v_1410_);
lean_dec_ref(v___x_1275_);
v___x_1411_ = lean_unsigned_to_nat(2u);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 4, v_r_1123_);
lean_ctor_set(v___x_1273_, 3, v_l_957_);
lean_ctor_set(v___x_1273_, 2, v_v_1410_);
lean_ctor_set(v___x_1273_, 1, v_k_1409_);
lean_ctor_set(v___x_1273_, 0, v___x_1411_);
v___x_1413_ = v___x_1273_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_k_1409_);
lean_ctor_set(v_reuseFailAlloc_1414_, 2, v_v_1410_);
lean_ctor_set(v_reuseFailAlloc_1414_, 3, v_l_957_);
lean_ctor_set(v_reuseFailAlloc_1414_, 4, v_r_1123_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
}
}
}
}
else
{
return v_l_957_;
}
}
else
{
return v_r_958_;
}
}
}
else
{
lean_object* v_impl_1421_; lean_object* v___x_1422_; 
v_impl_1421_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_953_, v_l_957_);
v___x_1422_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1421_))
{
if (!lean_is_scalar(v_r_958_))
{
lean_object* v_size_1423_; lean_object* v_size_1424_; lean_object* v_k_1425_; lean_object* v_v_1426_; lean_object* v_l_1427_; lean_object* v_r_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; uint8_t v___x_1431_; 
v_size_1423_ = lean_ctor_get(v_impl_1421_, 0);
v_size_1424_ = lean_ctor_get(v_r_958_, 0);
v_k_1425_ = lean_ctor_get(v_r_958_, 1);
v_v_1426_ = lean_ctor_get(v_r_958_, 2);
v_l_1427_ = lean_ctor_get(v_r_958_, 3);
lean_inc(v_l_1427_);
v_r_1428_ = lean_ctor_get(v_r_958_, 4);
v___x_1429_ = lean_unsigned_to_nat(3u);
v___x_1430_ = lean_nat_mul(v___x_1429_, v_size_1423_);
v___x_1431_ = lean_nat_dec_lt(v___x_1430_, v_size_1424_);
lean_dec(v___x_1430_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1435_; 
lean_dec(v_l_1427_);
v___x_1432_ = lean_nat_add(v___x_1422_, v_size_1423_);
v___x_1433_ = lean_nat_add(v___x_1432_, v_size_1424_);
lean_dec(v___x_1432_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 3, v_impl_1421_);
lean_ctor_set(v___x_960_, 0, v___x_1433_);
v___x_1435_ = v___x_960_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1436_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1436_, 3, v_impl_1421_);
lean_ctor_set(v_reuseFailAlloc_1436_, 4, v_r_958_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
return v___x_1435_;
}
}
else
{
lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1491_; 
lean_inc(v_r_1428_);
lean_inc(v_v_1426_);
lean_inc(v_k_1425_);
lean_inc(v_size_1424_);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1491_ == 0)
{
lean_object* v_unused_1492_; lean_object* v_unused_1493_; lean_object* v_unused_1494_; lean_object* v_unused_1495_; lean_object* v_unused_1496_; 
v_unused_1492_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1492_);
v_unused_1493_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v_r_958_, 2);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_r_958_, 1);
lean_dec(v_unused_1495_);
v_unused_1496_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_1496_);
v___x_1438_ = v_r_958_;
v_isShared_1439_ = v_isSharedCheck_1491_;
goto v_resetjp_1437_;
}
else
{
lean_dec(v_r_958_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1491_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v_size_1440_; lean_object* v_k_1441_; lean_object* v_v_1442_; lean_object* v_l_1443_; lean_object* v_r_1444_; lean_object* v_size_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
v_size_1440_ = lean_ctor_get(v_l_1427_, 0);
v_k_1441_ = lean_ctor_get(v_l_1427_, 1);
v_v_1442_ = lean_ctor_get(v_l_1427_, 2);
v_l_1443_ = lean_ctor_get(v_l_1427_, 3);
v_r_1444_ = lean_ctor_get(v_l_1427_, 4);
v_size_1445_ = lean_ctor_get(v_r_1428_, 0);
v___x_1446_ = lean_unsigned_to_nat(2u);
v___x_1447_ = lean_nat_mul(v___x_1446_, v_size_1445_);
v___x_1448_ = lean_nat_dec_lt(v_size_1440_, v___x_1447_);
lean_dec(v___x_1447_);
if (v___x_1448_ == 0)
{
lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1476_; 
lean_inc(v_r_1444_);
lean_inc(v_l_1443_);
lean_inc(v_v_1442_);
lean_inc(v_k_1441_);
v_isSharedCheck_1476_ = !lean_is_exclusive(v_l_1427_);
if (v_isSharedCheck_1476_ == 0)
{
lean_object* v_unused_1477_; lean_object* v_unused_1478_; lean_object* v_unused_1479_; lean_object* v_unused_1480_; lean_object* v_unused_1481_; 
v_unused_1477_ = lean_ctor_get(v_l_1427_, 4);
lean_dec(v_unused_1477_);
v_unused_1478_ = lean_ctor_get(v_l_1427_, 3);
lean_dec(v_unused_1478_);
v_unused_1479_ = lean_ctor_get(v_l_1427_, 2);
lean_dec(v_unused_1479_);
v_unused_1480_ = lean_ctor_get(v_l_1427_, 1);
lean_dec(v_unused_1480_);
v_unused_1481_ = lean_ctor_get(v_l_1427_, 0);
lean_dec(v_unused_1481_);
v___x_1450_ = v_l_1427_;
v_isShared_1451_ = v_isSharedCheck_1476_;
goto v_resetjp_1449_;
}
else
{
lean_dec(v_l_1427_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1476_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1466_; 
v___x_1452_ = lean_nat_add(v___x_1422_, v_size_1423_);
v___x_1453_ = lean_nat_add(v___x_1452_, v_size_1424_);
lean_dec(v_size_1424_);
if (!lean_is_scalar(v_l_1443_))
{
lean_object* v_size_1474_; 
v_size_1474_ = lean_ctor_get(v_l_1443_, 0);
lean_inc(v_size_1474_);
v___y_1466_ = v_size_1474_;
goto v___jp_1465_;
}
else
{
lean_object* v___x_1475_; 
v___x_1475_ = lean_unsigned_to_nat(0u);
v___y_1466_ = v___x_1475_;
goto v___jp_1465_;
}
v___jp_1454_:
{
lean_object* v___x_1458_; lean_object* v___x_1460_; 
v___x_1458_ = lean_nat_add(v___y_1456_, v___y_1457_);
lean_dec(v___y_1457_);
lean_dec(v___y_1456_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 4, v_r_1428_);
lean_ctor_set(v___x_1450_, 3, v_r_1444_);
lean_ctor_set(v___x_1450_, 2, v_v_1426_);
lean_ctor_set(v___x_1450_, 1, v_k_1425_);
lean_ctor_set(v___x_1450_, 0, v___x_1458_);
v___x_1460_ = v___x_1450_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v___x_1458_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_k_1425_);
lean_ctor_set(v_reuseFailAlloc_1464_, 2, v_v_1426_);
lean_ctor_set(v_reuseFailAlloc_1464_, 3, v_r_1444_);
lean_ctor_set(v_reuseFailAlloc_1464_, 4, v_r_1428_);
v___x_1460_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
lean_object* v___x_1462_; 
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 4, v___x_1460_);
lean_ctor_set(v___x_1438_, 3, v___y_1455_);
lean_ctor_set(v___x_1438_, 2, v_v_1442_);
lean_ctor_set(v___x_1438_, 1, v_k_1441_);
lean_ctor_set(v___x_1438_, 0, v___x_1453_);
v___x_1462_ = v___x_1438_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1453_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v_k_1441_);
lean_ctor_set(v_reuseFailAlloc_1463_, 2, v_v_1442_);
lean_ctor_set(v_reuseFailAlloc_1463_, 3, v___y_1455_);
lean_ctor_set(v_reuseFailAlloc_1463_, 4, v___x_1460_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
}
v___jp_1465_:
{
lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1467_ = lean_nat_add(v___x_1452_, v___y_1466_);
lean_dec(v___y_1466_);
lean_dec(v___x_1452_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_l_1443_);
lean_ctor_set(v___x_960_, 3, v_impl_1421_);
lean_ctor_set(v___x_960_, 0, v___x_1467_);
v___x_1469_ = v___x_960_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1473_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1473_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1473_, 3, v_impl_1421_);
lean_ctor_set(v_reuseFailAlloc_1473_, 4, v_l_1443_);
v___x_1469_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_nat_add(v___x_1422_, v_size_1445_);
if (!lean_is_scalar(v_r_1444_))
{
lean_object* v_size_1471_; 
v_size_1471_ = lean_ctor_get(v_r_1444_, 0);
lean_inc(v_size_1471_);
v___y_1455_ = v___x_1469_;
v___y_1456_ = v___x_1470_;
v___y_1457_ = v_size_1471_;
goto v___jp_1454_;
}
else
{
lean_object* v___x_1472_; 
v___x_1472_ = lean_unsigned_to_nat(0u);
v___y_1455_ = v___x_1469_;
v___y_1456_ = v___x_1470_;
v___y_1457_ = v___x_1472_;
goto v___jp_1454_;
}
}
}
}
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1486_; 
v___x_1482_ = lean_nat_add(v___x_1422_, v_size_1423_);
v___x_1483_ = lean_nat_add(v___x_1482_, v_size_1424_);
lean_dec(v_size_1424_);
v___x_1484_ = lean_nat_add(v___x_1482_, v_size_1440_);
lean_dec(v___x_1482_);
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 4, v_l_1427_);
lean_ctor_set(v___x_1438_, 3, v_impl_1421_);
lean_ctor_set(v___x_1438_, 2, v_v_956_);
lean_ctor_set(v___x_1438_, 1, v_k_955_);
lean_ctor_set(v___x_1438_, 0, v___x_1484_);
v___x_1486_ = v___x_1438_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1490_, 3, v_impl_1421_);
lean_ctor_set(v_reuseFailAlloc_1490_, 4, v_l_1427_);
v___x_1486_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
lean_object* v___x_1488_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_r_1428_);
lean_ctor_set(v___x_960_, 3, v___x_1486_);
lean_ctor_set(v___x_960_, 2, v_v_1426_);
lean_ctor_set(v___x_960_, 1, v_k_1425_);
lean_ctor_set(v___x_960_, 0, v___x_1483_);
v___x_1488_ = v___x_960_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v_k_1425_);
lean_ctor_set(v_reuseFailAlloc_1489_, 2, v_v_1426_);
lean_ctor_set(v_reuseFailAlloc_1489_, 3, v___x_1486_);
lean_ctor_set(v_reuseFailAlloc_1489_, 4, v_r_1428_);
v___x_1488_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
return v___x_1488_;
}
}
}
}
}
}
else
{
lean_object* v_size_1497_; lean_object* v___x_1498_; lean_object* v___x_1500_; 
v_size_1497_ = lean_ctor_get(v_impl_1421_, 0);
v___x_1498_ = lean_nat_add(v___x_1422_, v_size_1497_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 3, v_impl_1421_);
lean_ctor_set(v___x_960_, 0, v___x_1498_);
v___x_1500_ = v___x_960_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1501_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1501_, 3, v_impl_1421_);
lean_ctor_set(v_reuseFailAlloc_1501_, 4, v_r_958_);
v___x_1500_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
return v___x_1500_;
}
}
}
else
{
if (!lean_is_scalar(v_r_958_))
{
lean_object* v_l_1502_; 
v_l_1502_ = lean_ctor_get(v_r_958_, 3);
lean_inc(v_l_1502_);
if (!lean_is_scalar(v_l_1502_))
{
lean_object* v_r_1503_; 
v_r_1503_ = lean_ctor_get(v_r_958_, 4);
lean_inc(v_r_1503_);
if (!lean_is_scalar(v_r_1503_))
{
lean_object* v_size_1504_; lean_object* v_k_1505_; lean_object* v_v_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1519_; 
v_size_1504_ = lean_ctor_get(v_r_958_, 0);
v_k_1505_ = lean_ctor_get(v_r_958_, 1);
v_v_1506_ = lean_ctor_get(v_r_958_, 2);
v_isSharedCheck_1519_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1519_ == 0)
{
lean_object* v_unused_1520_; lean_object* v_unused_1521_; 
v_unused_1520_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1521_);
v___x_1508_ = v_r_958_;
v_isShared_1509_ = v_isSharedCheck_1519_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_v_1506_);
lean_inc(v_k_1505_);
lean_inc(v_size_1504_);
lean_dec(v_r_958_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1519_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v_size_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v_size_1510_ = lean_ctor_get(v_l_1502_, 0);
v___x_1511_ = lean_nat_add(v___x_1422_, v_size_1504_);
lean_dec(v_size_1504_);
v___x_1512_ = lean_nat_add(v___x_1422_, v_size_1510_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 4, v_l_1502_);
lean_ctor_set(v___x_1508_, 3, v_impl_1421_);
lean_ctor_set(v___x_1508_, 2, v_v_956_);
lean_ctor_set(v___x_1508_, 1, v_k_955_);
lean_ctor_set(v___x_1508_, 0, v___x_1512_);
v___x_1514_ = v___x_1508_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v___x_1512_);
lean_ctor_set(v_reuseFailAlloc_1518_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1518_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1518_, 3, v_impl_1421_);
lean_ctor_set(v_reuseFailAlloc_1518_, 4, v_l_1502_);
v___x_1514_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1516_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_r_1503_);
lean_ctor_set(v___x_960_, 3, v___x_1514_);
lean_ctor_set(v___x_960_, 2, v_v_1506_);
lean_ctor_set(v___x_960_, 1, v_k_1505_);
lean_ctor_set(v___x_960_, 0, v___x_1511_);
v___x_1516_ = v___x_960_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1511_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_k_1505_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_v_1506_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v___x_1514_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_r_1503_);
v___x_1516_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
return v___x_1516_;
}
}
}
}
else
{
lean_object* v_k_1522_; lean_object* v_v_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1546_; 
v_k_1522_ = lean_ctor_get(v_r_958_, 1);
v_v_1523_ = lean_ctor_get(v_r_958_, 2);
v_isSharedCheck_1546_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1546_ == 0)
{
lean_object* v_unused_1547_; lean_object* v_unused_1548_; lean_object* v_unused_1549_; 
v_unused_1547_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1547_);
v_unused_1548_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1548_);
v_unused_1549_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_1549_);
v___x_1525_ = v_r_958_;
v_isShared_1526_ = v_isSharedCheck_1546_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_v_1523_);
lean_inc(v_k_1522_);
lean_dec(v_r_958_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1546_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v_k_1527_; lean_object* v_v_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1542_; 
v_k_1527_ = lean_ctor_get(v_l_1502_, 1);
v_v_1528_ = lean_ctor_get(v_l_1502_, 2);
v_isSharedCheck_1542_ = !lean_is_exclusive(v_l_1502_);
if (v_isSharedCheck_1542_ == 0)
{
lean_object* v_unused_1543_; lean_object* v_unused_1544_; lean_object* v_unused_1545_; 
v_unused_1543_ = lean_ctor_get(v_l_1502_, 4);
lean_dec(v_unused_1543_);
v_unused_1544_ = lean_ctor_get(v_l_1502_, 3);
lean_dec(v_unused_1544_);
v_unused_1545_ = lean_ctor_get(v_l_1502_, 0);
lean_dec(v_unused_1545_);
v___x_1530_ = v_l_1502_;
v_isShared_1531_ = v_isSharedCheck_1542_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_v_1528_);
lean_inc(v_k_1527_);
lean_dec(v_l_1502_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1542_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1532_; lean_object* v___x_1534_; 
v___x_1532_ = lean_unsigned_to_nat(3u);
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 4, v_r_1503_);
lean_ctor_set(v___x_1530_, 3, v_r_1503_);
lean_ctor_set(v___x_1530_, 2, v_v_956_);
lean_ctor_set(v___x_1530_, 1, v_k_955_);
lean_ctor_set(v___x_1530_, 0, v___x_1422_);
v___x_1534_ = v___x_1530_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1541_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1541_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1541_, 3, v_r_1503_);
lean_ctor_set(v_reuseFailAlloc_1541_, 4, v_r_1503_);
v___x_1534_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1536_; 
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 3, v_r_1503_);
lean_ctor_set(v___x_1525_, 0, v___x_1422_);
v___x_1536_ = v___x_1525_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1540_, 1, v_k_1522_);
lean_ctor_set(v_reuseFailAlloc_1540_, 2, v_v_1523_);
lean_ctor_set(v_reuseFailAlloc_1540_, 3, v_r_1503_);
lean_ctor_set(v_reuseFailAlloc_1540_, 4, v_r_1503_);
v___x_1536_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
lean_object* v___x_1538_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v___x_1536_);
lean_ctor_set(v___x_960_, 3, v___x_1534_);
lean_ctor_set(v___x_960_, 2, v_v_1528_);
lean_ctor_set(v___x_960_, 1, v_k_1527_);
lean_ctor_set(v___x_960_, 0, v___x_1532_);
v___x_1538_ = v___x_960_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v___x_1532_);
lean_ctor_set(v_reuseFailAlloc_1539_, 1, v_k_1527_);
lean_ctor_set(v_reuseFailAlloc_1539_, 2, v_v_1528_);
lean_ctor_set(v_reuseFailAlloc_1539_, 3, v___x_1534_);
lean_ctor_set(v_reuseFailAlloc_1539_, 4, v___x_1536_);
v___x_1538_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
return v___x_1538_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1550_; 
v_r_1550_ = lean_ctor_get(v_r_958_, 4);
lean_inc(v_r_1550_);
if (!lean_is_scalar(v_r_1550_))
{
lean_object* v_k_1551_; lean_object* v_v_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1563_; 
v_k_1551_ = lean_ctor_get(v_r_958_, 1);
v_v_1552_ = lean_ctor_get(v_r_958_, 2);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1563_ == 0)
{
lean_object* v_unused_1564_; lean_object* v_unused_1565_; lean_object* v_unused_1566_; 
v_unused_1564_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1564_);
v_unused_1565_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1565_);
v_unused_1566_ = lean_ctor_get(v_r_958_, 0);
lean_dec(v_unused_1566_);
v___x_1554_ = v_r_958_;
v_isShared_1555_ = v_isSharedCheck_1563_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_v_1552_);
lean_inc(v_k_1551_);
lean_dec(v_r_958_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1563_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1556_; lean_object* v___x_1558_; 
v___x_1556_ = lean_unsigned_to_nat(3u);
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_l_1502_);
lean_ctor_set(v___x_1554_, 2, v_v_956_);
lean_ctor_set(v___x_1554_, 1, v_k_955_);
lean_ctor_set(v___x_1554_, 0, v___x_1422_);
v___x_1558_ = v___x_1554_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1562_, 3, v_l_1502_);
lean_ctor_set(v_reuseFailAlloc_1562_, 4, v_l_1502_);
v___x_1558_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
lean_object* v___x_1560_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v_r_1550_);
lean_ctor_set(v___x_960_, 3, v___x_1558_);
lean_ctor_set(v___x_960_, 2, v_v_1552_);
lean_ctor_set(v___x_960_, 1, v_k_1551_);
lean_ctor_set(v___x_960_, 0, v___x_1556_);
v___x_1560_ = v___x_960_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v___x_1556_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v_k_1551_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v_v_1552_);
lean_ctor_set(v_reuseFailAlloc_1561_, 3, v___x_1558_);
lean_ctor_set(v_reuseFailAlloc_1561_, 4, v_r_1550_);
v___x_1560_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
return v___x_1560_;
}
}
}
}
else
{
lean_object* v_size_1567_; lean_object* v_k_1568_; lean_object* v_v_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1580_; 
v_size_1567_ = lean_ctor_get(v_r_958_, 0);
v_k_1568_ = lean_ctor_get(v_r_958_, 1);
v_v_1569_ = lean_ctor_get(v_r_958_, 2);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_r_958_);
if (v_isSharedCheck_1580_ == 0)
{
lean_object* v_unused_1581_; lean_object* v_unused_1582_; 
v_unused_1581_ = lean_ctor_get(v_r_958_, 4);
lean_dec(v_unused_1581_);
v_unused_1582_ = lean_ctor_get(v_r_958_, 3);
lean_dec(v_unused_1582_);
v___x_1571_ = v_r_958_;
v_isShared_1572_ = v_isSharedCheck_1580_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_v_1569_);
lean_inc(v_k_1568_);
lean_inc(v_size_1567_);
lean_dec(v_r_958_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1580_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v___x_1574_; 
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 3, v_r_1550_);
v___x_1574_ = v___x_1571_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_size_1567_);
lean_ctor_set(v_reuseFailAlloc_1579_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1579_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1579_, 3, v_r_1550_);
lean_ctor_set(v_reuseFailAlloc_1579_, 4, v_r_1550_);
v___x_1574_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1575_; lean_object* v___x_1577_; 
v___x_1575_ = lean_unsigned_to_nat(2u);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 4, v___x_1574_);
lean_ctor_set(v___x_960_, 3, v_r_1550_);
lean_ctor_set(v___x_960_, 0, v___x_1575_);
v___x_1577_ = v___x_960_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v___x_1575_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_r_1550_);
lean_ctor_set(v_reuseFailAlloc_1578_, 4, v___x_1574_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
return v___x_1577_;
}
}
}
}
}
}
else
{
lean_object* v___x_1584_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 3, v_r_958_);
lean_ctor_set(v___x_960_, 0, v___x_1422_);
v___x_1584_ = v___x_960_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v___x_1422_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_k_955_);
lean_ctor_set(v_reuseFailAlloc_1585_, 2, v_v_956_);
lean_ctor_set(v_reuseFailAlloc_1585_, 3, v_r_958_);
lean_ctor_set(v_reuseFailAlloc_1585_, 4, v_r_958_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
}
}
else
{
return v_t_954_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg___boxed(lean_object* v_k_1588_, lean_object* v_t_1589_){
_start:
{
lean_object* v_res_1590_; 
v_res_1590_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1588_, v_t_1589_);
lean_dec(v_k_1588_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(lean_object* v_init_1591_, lean_object* v_x_1592_){
_start:
{
if (!lean_is_scalar(v_x_1592_))
{
lean_object* v_v_1593_; lean_object* v_l_1594_; lean_object* v_r_1595_; lean_object* v___x_1596_; lean_object* v_ordered_1597_; lean_object* v_index_1598_; lean_object* v_lin_1599_; lean_object* v_k_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v_i_1604_; lean_object* v___x_1605_; 
v_v_1593_ = lean_ctor_get(v_x_1592_, 2);
lean_inc(v_v_1593_);
v_l_1594_ = lean_ctor_get(v_x_1592_, 3);
lean_inc(v_l_1594_);
v_r_1595_ = lean_ctor_get(v_x_1592_, 4);
lean_inc(v_r_1595_);
lean_dec_ref_known(v_x_1592_, 5);
v___x_1596_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_init_1591_, v_r_1595_);
v_ordered_1597_ = lean_ctor_get(v___x_1596_, 0);
v_index_1598_ = lean_ctor_get(v___x_1596_, 1);
v_lin_1599_ = lean_ctor_get(v_v_1593_, 0);
v_k_1600_ = lean_ctor_get(v_v_1593_, 1);
v___x_1601_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1602_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_ordered_1597_, v___x_1601_);
v___x_1603_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v_i_1604_ = lean_int_sub(v___x_1602_, v___x_1603_);
lean_dec(v___x_1602_);
lean_inc_ref(v___x_1596_);
v___x_1605_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v___x_1596_, v_lin_1599_);
if (lean_obj_tag(v___x_1605_) == 1)
{
lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1622_; 
lean_inc_ref(v_index_1598_);
lean_inc(v_ordered_1597_);
v_isSharedCheck_1622_ = !lean_is_exclusive(v___x_1596_);
if (v_isSharedCheck_1622_ == 0)
{
lean_object* v_unused_1623_; lean_object* v_unused_1624_; 
v_unused_1623_ = lean_ctor_get(v___x_1596_, 1);
lean_dec(v_unused_1623_);
v_unused_1624_ = lean_ctor_get(v___x_1596_, 0);
lean_dec(v_unused_1624_);
v___x_1607_ = v___x_1596_;
v_isShared_1608_ = v_isSharedCheck_1622_;
goto v_resetjp_1606_;
}
else
{
lean_dec(v___x_1596_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1622_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v_val_1609_; lean_object* v_snd_1610_; lean_object* v_fst_1611_; lean_object* v_k_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
v_val_1609_ = lean_ctor_get(v___x_1605_, 0);
lean_inc(v_val_1609_);
lean_dec_ref_known(v___x_1605_, 1);
v_snd_1610_ = lean_ctor_get(v_val_1609_, 1);
lean_inc(v_snd_1610_);
v_fst_1611_ = lean_ctor_get(v_val_1609_, 0);
lean_inc(v_fst_1611_);
lean_dec(v_val_1609_);
v_k_1612_ = lean_ctor_get(v_snd_1610_, 1);
v___x_1613_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_fst_1611_, v_ordered_1597_);
lean_dec(v_fst_1611_);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 0, v___x_1613_);
v___x_1615_ = v___x_1607_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1621_, 1, v_index_1598_);
v___x_1615_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
uint8_t v___x_1616_; 
v___x_1616_ = lean_int_dec_lt(v_k_1600_, v_k_1612_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; 
lean_dec(v_snd_1610_);
v___x_1617_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1615_, v_i_1604_, v_v_1593_);
v_init_1591_ = v___x_1617_;
v_x_1592_ = v_l_1594_;
goto _start;
}
else
{
lean_object* v___x_1619_; 
lean_dec(v_v_1593_);
v___x_1619_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1615_, v_i_1604_, v_snd_1610_);
v_init_1591_ = v___x_1619_;
v_x_1592_ = v_l_1594_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1625_; 
lean_dec(v___x_1605_);
v___x_1625_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1596_, v_i_1604_, v_v_1593_);
v_init_1591_ = v___x_1625_;
v_x_1592_ = v_l_1594_;
goto _start;
}
}
else
{
return v_init_1591_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds(lean_object* v_as_1627_, lean_object* v_bs_1628_){
_start:
{
lean_object* v_ordered_1629_; 
v_ordered_1629_ = lean_ctor_get(v_as_1627_, 0);
if (!lean_is_scalar(v_ordered_1629_))
{
lean_object* v_ordered_1630_; 
v_ordered_1630_ = lean_ctor_get(v_bs_1628_, 0);
if (!lean_is_scalar(v_ordered_1630_))
{
lean_object* v_size_1631_; lean_object* v_size_1632_; uint8_t v___x_1633_; 
v_size_1631_ = lean_ctor_get(v_ordered_1629_, 0);
v_size_1632_ = lean_ctor_get(v_ordered_1630_, 0);
v___x_1633_ = lean_nat_dec_le(v_size_1632_, v_size_1631_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; 
lean_inc_ref(v_ordered_1629_);
lean_dec_ref(v_as_1627_);
v___x_1634_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_bs_1628_, v_ordered_1629_);
return v___x_1634_;
}
else
{
lean_object* v___x_1635_; 
lean_inc_ref(v_ordered_1630_);
lean_dec_ref(v_bs_1628_);
v___x_1635_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_as_1627_, v_ordered_1630_);
return v___x_1635_;
}
}
else
{
lean_dec_ref(v_bs_1628_);
return v_as_1627_;
}
}
else
{
lean_dec_ref(v_as_1627_);
return v_bs_1628_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(lean_object* v_00_u03b2_1636_, lean_object* v_k_1637_, lean_object* v_t_1638_, lean_object* v_h_1639_){
_start:
{
lean_object* v___x_1640_; 
v___x_1640_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1637_, v_t_1638_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___boxed(lean_object* v_00_u03b2_1641_, lean_object* v_k_1642_, lean_object* v_t_1643_, lean_object* v_h_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(v_00_u03b2_1641_, v_k_1642_, v_t_1643_, v_h_1644_);
lean_dec(v_k_1642_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3(lean_object* v_init_1646_, lean_object* v_t_1647_){
_start:
{
lean_object* v___x_1648_; 
v___x_1648_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1646_, v_t_1647_);
return v___x_1648_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(lean_object* v_snd_1649_, lean_object* v_bs_1650_, lean_object* v_as_1651_, lean_object* v_init_1652_, lean_object* v_x_1653_){
_start:
{
if (!lean_is_scalar(v_x_1653_))
{
lean_object* v_k_1654_; lean_object* v_v_1655_; lean_object* v_l_1656_; lean_object* v_r_1657_; lean_object* v___x_1658_; lean_object* v_a_1659_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v_lin_1665_; lean_object* v_k_1666_; lean_object* v___x_1667_; 
v_k_1654_ = lean_ctor_get(v_x_1653_, 1);
lean_inc(v_k_1654_);
v_v_1655_ = lean_ctor_get(v_x_1653_, 2);
lean_inc(v_v_1655_);
v_l_1656_ = lean_ctor_get(v_x_1653_, 3);
lean_inc(v_l_1656_);
v_r_1657_ = lean_ctor_get(v_x_1653_, 4);
lean_inc(v_r_1657_);
lean_dec_ref_known(v_x_1653_, 5);
lean_inc_ref_n(v_snd_1649_, 2);
v___x_1658_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1649_, v_bs_1650_, v_as_1651_, v_init_1652_, v_l_1656_);
v_a_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc(v_a_1659_);
lean_dec_ref(v___x_1658_);
v_lin_1665_ = lean_ctor_get(v_v_1655_, 0);
v_k_1666_ = lean_ctor_get(v_v_1655_, 1);
v___x_1667_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_snd_1649_, v_lin_1665_);
if (lean_obj_tag(v___x_1667_) == 1)
{
lean_object* v_val_1668_; lean_object* v_fst_1669_; lean_object* v_snd_1670_; lean_object* v___y_1672_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1680_; lean_object* v_ordered_1684_; 
v_val_1668_ = lean_ctor_get(v___x_1667_, 0);
lean_inc(v_val_1668_);
lean_dec_ref_known(v___x_1667_, 1);
v_fst_1669_ = lean_ctor_get(v_val_1668_, 0);
lean_inc(v_fst_1669_);
v_snd_1670_ = lean_ctor_get(v_val_1668_, 1);
lean_inc(v_snd_1670_);
lean_dec(v_val_1668_);
v_ordered_1684_ = lean_ctor_get(v_as_1651_, 0);
if (!lean_is_scalar(v_ordered_1684_))
{
lean_object* v_size_1685_; 
v_size_1685_ = lean_ctor_get(v_ordered_1684_, 0);
v___y_1680_ = v_size_1685_;
goto v___jp_1679_;
}
else
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_unsigned_to_nat(0u);
v___y_1680_ = v___x_1686_;
goto v___jp_1679_;
}
v___jp_1671_:
{
lean_object* v_k_1673_; uint8_t v___x_1674_; 
v_k_1673_ = lean_ctor_get(v_snd_1670_, 1);
v___x_1674_ = lean_int_dec_le(v_k_1666_, v_k_1673_);
if (v___x_1674_ == 0)
{
lean_dec(v_v_1655_);
v___y_1661_ = v___y_1672_;
v___y_1662_ = v_snd_1670_;
goto v___jp_1660_;
}
else
{
lean_dec(v_snd_1670_);
v___y_1661_ = v___y_1672_;
v___y_1662_ = v_v_1655_;
goto v___jp_1660_;
}
}
v___jp_1675_:
{
uint8_t v___x_1678_; 
v___x_1678_ = lean_nat_dec_le(v___y_1676_, v___y_1677_);
if (v___x_1678_ == 0)
{
lean_dec(v_k_1654_);
v___y_1672_ = v_fst_1669_;
goto v___jp_1671_;
}
else
{
lean_dec(v_fst_1669_);
v___y_1672_ = v_k_1654_;
goto v___jp_1671_;
}
}
v___jp_1679_:
{
lean_object* v_ordered_1681_; 
v_ordered_1681_ = lean_ctor_get(v_bs_1650_, 0);
if (!lean_is_scalar(v_ordered_1681_))
{
lean_object* v_size_1682_; 
v_size_1682_ = lean_ctor_get(v_ordered_1681_, 0);
v___y_1676_ = v___y_1680_;
v___y_1677_ = v_size_1682_;
goto v___jp_1675_;
}
else
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_unsigned_to_nat(0u);
v___y_1676_ = v___y_1680_;
v___y_1677_ = v___x_1683_;
goto v___jp_1675_;
}
}
}
else
{
lean_dec(v___x_1667_);
lean_dec(v_v_1655_);
lean_dec(v_k_1654_);
v_init_1652_ = v_a_1659_;
v_x_1653_ = v_r_1657_;
goto _start;
}
v___jp_1660_:
{
lean_object* v___x_1663_; 
v___x_1663_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_a_1659_, v___y_1661_, v___y_1662_);
v_init_1652_ = v___x_1663_;
v_x_1653_ = v_r_1657_;
goto _start;
}
}
else
{
lean_object* v___x_1688_; 
lean_dec_ref(v_snd_1649_);
v___x_1688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1688_, 0, v_init_1652_);
return v___x_1688_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0___boxed(lean_object* v_snd_1689_, lean_object* v_bs_1690_, lean_object* v_as_1691_, lean_object* v_init_1692_, lean_object* v_x_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1689_, v_bs_1690_, v_as_1691_, v_init_1692_, v_x_1693_);
lean_dec_ref(v_as_1691_);
lean_dec_ref(v_bs_1690_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds(lean_object* v_as_1695_, lean_object* v_bs_1696_){
_start:
{
lean_object* v_ordered_1698_; lean_object* v_snd_1699_; lean_object* v_ordered_1703_; lean_object* v___y_1705_; lean_object* v___y_1706_; lean_object* v___y_1710_; 
v_ordered_1703_ = lean_ctor_get(v_as_1695_, 0);
if (!lean_is_scalar(v_ordered_1703_))
{
lean_object* v_size_1714_; 
v_size_1714_ = lean_ctor_get(v_ordered_1703_, 0);
lean_inc(v_size_1714_);
v___y_1710_ = v_size_1714_;
goto v___jp_1709_;
}
else
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_unsigned_to_nat(0u);
v___y_1710_ = v___x_1715_;
goto v___jp_1709_;
}
v___jp_1697_:
{
lean_object* v_result_1700_; lean_object* v___x_1701_; lean_object* v_a_1702_; 
v_result_1700_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_1701_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1699_, v_bs_1696_, v_as_1695_, v_result_1700_, v_ordered_1698_);
lean_dec_ref(v_as_1695_);
lean_dec_ref(v_bs_1696_);
v_a_1702_ = lean_ctor_get(v___x_1701_, 0);
lean_inc(v_a_1702_);
lean_dec_ref(v___x_1701_);
return v_a_1702_;
}
v___jp_1704_:
{
uint8_t v___x_1707_; 
v___x_1707_ = lean_nat_dec_le(v___y_1705_, v___y_1706_);
lean_dec(v___y_1706_);
lean_dec(v___y_1705_);
if (v___x_1707_ == 0)
{
lean_object* v_ordered_1708_; 
v_ordered_1708_ = lean_ctor_get(v_bs_1696_, 0);
lean_inc_ref(v_as_1695_);
lean_inc(v_ordered_1708_);
v_ordered_1698_ = v_ordered_1708_;
v_snd_1699_ = v_as_1695_;
goto v___jp_1697_;
}
else
{
lean_inc_ref(v_bs_1696_);
lean_inc(v_ordered_1703_);
v_ordered_1698_ = v_ordered_1703_;
v_snd_1699_ = v_bs_1696_;
goto v___jp_1697_;
}
}
v___jp_1709_:
{
lean_object* v_ordered_1711_; 
v_ordered_1711_ = lean_ctor_get(v_bs_1696_, 0);
if (!lean_is_scalar(v_ordered_1711_))
{
lean_object* v_size_1712_; 
v_size_1712_ = lean_ctor_get(v_ordered_1711_, 0);
lean_inc(v_size_1712_);
v___y_1705_ = v___y_1710_;
v___y_1706_ = v_size_1712_;
goto v___jp_1704_;
}
else
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_unsigned_to_nat(0u);
v___y_1705_ = v___y_1710_;
v___y_1706_ = v___x_1713_;
goto v___jp_1704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(lean_object* v_a_1716_, lean_object* v_x_1717_){
_start:
{
if (!lean_is_scalar(v_x_1717_))
{
lean_object* v_key_1719_; lean_object* v_value_1720_; lean_object* v_tail_1721_; size_t v___x_1722_; size_t v___x_1723_; uint8_t v___x_1724_; 
v_key_1719_ = lean_ctor_get(v_x_1717_, 0);
v_value_1720_ = lean_ctor_get(v_x_1717_, 1);
v_tail_1721_ = lean_ctor_get(v_x_1717_, 2);
v___x_1722_ = lean_ptr_addr(v_key_1719_);
v___x_1723_ = lean_ptr_addr(v_a_1716_);
v___x_1724_ = lean_usize_dec_eq(v___x_1722_, v___x_1723_);
if (v___x_1724_ == 0)
{
v_x_1717_ = v_tail_1721_;
goto _start;
}
else
{
lean_object* v___x_1726_; 
lean_inc(v_value_1720_);
v___x_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1726_, 0, v_value_1720_);
return v___x_1726_;
}
}
else
{
lean_object* v___x_1718_; 
v___x_1718_ = lean_box(0);
return v___x_1718_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg___boxed(lean_object* v_a_1727_, lean_object* v_x_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1727_, v_x_1728_);
lean_dec(v_x_1728_);
lean_dec_ref(v_a_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(lean_object* v_x_1730_, lean_object* v_x_1731_){
_start:
{
if (!lean_is_scalar(v_x_1731_))
{
lean_object* v_key_1732_; lean_object* v_value_1733_; lean_object* v_tail_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1760_; 
v_key_1732_ = lean_ctor_get(v_x_1731_, 0);
v_value_1733_ = lean_ctor_get(v_x_1731_, 1);
v_tail_1734_ = lean_ctor_get(v_x_1731_, 2);
v_isSharedCheck_1760_ = !lean_is_exclusive(v_x_1731_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1736_ = v_x_1731_;
v_isShared_1737_ = v_isSharedCheck_1760_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_tail_1734_);
lean_inc(v_value_1733_);
lean_inc(v_key_1732_);
lean_dec(v_x_1731_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1760_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; size_t v___x_1741_; uint64_t v___x_1742_; uint64_t v___x_1743_; uint64_t v___x_1744_; uint64_t v_fold_1745_; uint64_t v___x_1746_; uint64_t v___x_1747_; uint64_t v___x_1748_; size_t v___x_1749_; size_t v___x_1750_; size_t v___x_1751_; size_t v___x_1752_; size_t v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1756_; 
v___x_1738_ = lean_array_get_size(v_x_1730_);
v___x_1739_ = lean_ptr_addr(v_key_1732_);
v___x_1740_ = ((size_t)3ULL);
v___x_1741_ = lean_usize_shift_right(v___x_1739_, v___x_1740_);
v___x_1742_ = lean_usize_to_uint64(v___x_1741_);
v___x_1743_ = 32ULL;
v___x_1744_ = lean_uint64_shift_right(v___x_1742_, v___x_1743_);
v_fold_1745_ = lean_uint64_xor(v___x_1742_, v___x_1744_);
v___x_1746_ = 16ULL;
v___x_1747_ = lean_uint64_shift_right(v_fold_1745_, v___x_1746_);
v___x_1748_ = lean_uint64_xor(v_fold_1745_, v___x_1747_);
v___x_1749_ = lean_uint64_to_usize(v___x_1748_);
v___x_1750_ = lean_usize_of_nat(v___x_1738_);
v___x_1751_ = ((size_t)1ULL);
v___x_1752_ = lean_usize_sub(v___x_1750_, v___x_1751_);
v___x_1753_ = lean_usize_land(v___x_1749_, v___x_1752_);
v___x_1754_ = lean_array_uget_borrowed(v_x_1730_, v___x_1753_);
lean_inc(v___x_1754_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 2, v___x_1754_);
v___x_1756_ = v___x_1736_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_key_1732_);
lean_ctor_set(v_reuseFailAlloc_1759_, 1, v_value_1733_);
lean_ctor_set(v_reuseFailAlloc_1759_, 2, v___x_1754_);
v___x_1756_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
lean_object* v___x_1757_; 
v___x_1757_ = lean_array_uset(v_x_1730_, v___x_1753_, v___x_1756_);
v_x_1730_ = v___x_1757_;
v_x_1731_ = v_tail_1734_;
goto _start;
}
}
}
else
{
return v_x_1730_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(lean_object* v_i_1761_, lean_object* v_source_1762_, lean_object* v_target_1763_){
_start:
{
lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1764_ = lean_array_get_size(v_source_1762_);
v___x_1765_ = lean_nat_dec_lt(v_i_1761_, v___x_1764_);
if (v___x_1765_ == 0)
{
lean_dec_ref(v_source_1762_);
lean_dec(v_i_1761_);
return v_target_1763_;
}
else
{
lean_object* v_xs_1766_; lean_object* v_es_1767_; lean_object* v___x_1768_; lean_object* v_source_1769_; lean_object* v_target_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v_xs_1766_ = lean_ensure_exclusive_array(v_source_1762_);
v_es_1767_ = lean_array_fget_borrowed(v_xs_1766_, v_i_1761_);
v___x_1768_ = lean_box(0);
v_source_1769_ = lean_array_fset_exclusive_no_dec(v_xs_1766_, v_i_1761_, v___x_1768_);
v_target_1770_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_target_1763_, v_es_1767_);
v___x_1771_ = lean_unsigned_to_nat(1u);
v___x_1772_ = lean_nat_add(v_i_1761_, v___x_1771_);
lean_dec(v_i_1761_);
v_i_1761_ = v___x_1772_;
v_source_1762_ = v_source_1769_;
v_target_1763_ = v_target_1770_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(lean_object* v_data_1774_){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v_nbuckets_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
v___x_1775_ = lean_array_get_size(v_data_1774_);
v___x_1776_ = lean_unsigned_to_nat(2u);
v_nbuckets_1777_ = lean_nat_mul(v___x_1775_, v___x_1776_);
v___x_1778_ = lean_unsigned_to_nat(0u);
v___x_1779_ = lean_box(0);
v___x_1780_ = lean_mk_array(v_nbuckets_1777_, v___x_1779_);
v___x_1781_ = lean_array_propagate_mark(v_data_1774_, v___x_1780_);
v___x_1782_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(v___x_1778_, v_data_1774_, v___x_1781_);
return v___x_1782_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(lean_object* v_e_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_){
_start:
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_e_1783_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
if (v___y_1793_ == 0)
{
lean_object* v___x_1794_; lean_object* v_vars_1795_; lean_object* v_directions_1796_; lean_object* v___x_1798_; uint8_t v_isShared_1799_; uint8_t v_isSharedCheck_1852_; 
v___x_1794_ = lean_st_ref_take(v_a_1784_);
v_vars_1795_ = lean_ctor_get(v___x_1794_, 0);
v_directions_1796_ = lean_ctor_get(v___x_1794_, 1);
v_isSharedCheck_1852_ = !lean_is_exclusive(v___x_1794_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1798_ = v___x_1794_;
v_isShared_1799_ = v_isSharedCheck_1852_;
goto v_resetjp_1797_;
}
else
{
lean_inc(v_directions_1796_);
lean_inc(v_vars_1795_);
lean_dec(v___x_1794_);
v___x_1798_ = lean_box(0);
v_isShared_1799_ = v_isSharedCheck_1852_;
goto v_resetjp_1797_;
}
v_resetjp_1797_:
{
lean_object* v___y_1801_; lean_object* v___y_1802_; lean_object* v_size_1808_; lean_object* v_buckets_1809_; lean_object* v___x_1810_; size_t v___x_1811_; size_t v___x_1812_; size_t v___x_1813_; uint64_t v___x_1814_; uint64_t v___x_1815_; uint64_t v___x_1816_; uint64_t v_fold_1817_; uint64_t v___x_1818_; uint64_t v___x_1819_; uint64_t v___x_1820_; size_t v___x_1821_; size_t v___x_1822_; size_t v___x_1823_; size_t v___x_1824_; size_t v___x_1825_; lean_object* v_bkt_1826_; lean_object* v___x_1827_; 
v_size_1808_ = lean_ctor_get(v_vars_1795_, 0);
v_buckets_1809_ = lean_ctor_get(v_vars_1795_, 1);
v___x_1810_ = lean_array_get_size(v_buckets_1809_);
v___x_1811_ = lean_ptr_addr(v___y_1792_);
v___x_1812_ = ((size_t)3ULL);
v___x_1813_ = lean_usize_shift_right(v___x_1811_, v___x_1812_);
v___x_1814_ = lean_usize_to_uint64(v___x_1813_);
v___x_1815_ = 32ULL;
v___x_1816_ = lean_uint64_shift_right(v___x_1814_, v___x_1815_);
v_fold_1817_ = lean_uint64_xor(v___x_1814_, v___x_1816_);
v___x_1818_ = 16ULL;
v___x_1819_ = lean_uint64_shift_right(v_fold_1817_, v___x_1818_);
v___x_1820_ = lean_uint64_xor(v_fold_1817_, v___x_1819_);
v___x_1821_ = lean_uint64_to_usize(v___x_1820_);
v___x_1822_ = lean_usize_of_nat(v___x_1810_);
v___x_1823_ = ((size_t)1ULL);
v___x_1824_ = lean_usize_sub(v___x_1822_, v___x_1823_);
v___x_1825_ = lean_usize_land(v___x_1821_, v___x_1824_);
v_bkt_1826_ = lean_array_uget_borrowed(v_buckets_1809_, v___x_1825_);
v___x_1827_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v___y_1792_, v_bkt_1826_);
if (!lean_is_scalar(v___x_1827_))
{
lean_object* v_val_1851_; 
lean_dec(v___y_1792_);
v_val_1851_ = lean_ctor_get(v___x_1827_, 0);
lean_inc(v_val_1851_);
lean_dec_ref_known(v___x_1827_, 1);
v___y_1801_ = v_vars_1795_;
v___y_1802_ = v_val_1851_;
goto v___jp_1800_;
}
else
{
lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1848_; 
lean_inc_ref(v_buckets_1809_);
lean_inc(v_size_1808_);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_vars_1795_);
if (v_isSharedCheck_1848_ == 0)
{
lean_object* v_unused_1849_; lean_object* v_unused_1850_; 
v_unused_1849_ = lean_ctor_get(v_vars_1795_, 1);
lean_dec(v_unused_1849_);
v_unused_1850_ = lean_ctor_get(v_vars_1795_, 0);
lean_dec(v_unused_1850_);
v___x_1829_ = v_vars_1795_;
v_isShared_1830_ = v_isSharedCheck_1848_;
goto v_resetjp_1828_;
}
else
{
lean_dec(v_vars_1795_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1848_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v___x_1831_; lean_object* v_size_x27_1832_; lean_object* v___x_1833_; lean_object* v_buckets_x27_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v___x_1831_ = lean_unsigned_to_nat(1u);
v_size_x27_1832_ = lean_nat_add(v_size_1808_, v___x_1831_);
lean_inc(v_bkt_1826_);
lean_inc(v_size_1808_);
v___x_1833_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1833_, 0, v___y_1792_);
lean_ctor_set(v___x_1833_, 1, v_size_1808_);
lean_ctor_set(v___x_1833_, 2, v_bkt_1826_);
v_buckets_x27_1834_ = lean_array_uset(v_buckets_1809_, v___x_1825_, v___x_1833_);
v___x_1835_ = lean_unsigned_to_nat(4u);
v___x_1836_ = lean_nat_mul(v_size_x27_1832_, v___x_1835_);
v___x_1837_ = lean_unsigned_to_nat(3u);
v___x_1838_ = lean_nat_div(v___x_1836_, v___x_1837_);
lean_dec(v___x_1836_);
v___x_1839_ = lean_array_get_size(v_buckets_x27_1834_);
v___x_1840_ = lean_nat_dec_le(v___x_1838_, v___x_1839_);
lean_dec(v___x_1838_);
if (v___x_1840_ == 0)
{
lean_object* v_val_1841_; lean_object* v___x_1843_; 
v_val_1841_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(v_buckets_x27_1834_);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 1, v_val_1841_);
lean_ctor_set(v___x_1829_, 0, v_size_x27_1832_);
v___x_1843_ = v___x_1829_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v_size_x27_1832_);
lean_ctor_set(v_reuseFailAlloc_1844_, 1, v_val_1841_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
v___y_1801_ = v___x_1843_;
v___y_1802_ = v_size_1808_;
goto v___jp_1800_;
}
}
else
{
lean_object* v___x_1846_; 
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 1, v_buckets_x27_1834_);
lean_ctor_set(v___x_1829_, 0, v_size_x27_1832_);
v___x_1846_ = v___x_1829_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v_size_x27_1832_);
lean_ctor_set(v_reuseFailAlloc_1847_, 1, v_buckets_x27_1834_);
v___x_1846_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
v___y_1801_ = v___x_1846_;
v___y_1802_ = v_size_1808_;
goto v___jp_1800_;
}
}
}
}
v___jp_1800_:
{
lean_object* v___x_1804_; 
if (v_isShared_1799_ == 0)
{
lean_ctor_set(v___x_1798_, 0, v___y_1801_);
v___x_1804_ = v___x_1798_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v___y_1801_);
lean_ctor_set(v_reuseFailAlloc_1807_, 1, v_directions_1796_);
v___x_1804_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1805_; uint8_t v_tag_1806_; 
v___x_1805_ = lean_st_ref_put(v_a_1784_, v___x_1804_);
v_tag_1806_ = 0;
struct lean_results_1 _res = {v___y_1802_, v_tag_1806_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1853_; 
v_tag_1853_ = 1;
struct lean_results_1 _res = {v___y_1792_, v_tag_1853_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg___boxed(lean_object* v_e_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v_res_1863_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_1854_, v_a_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_);
v_res_1863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1863_, 0, _res.v0);
}
lean_dec(v_a_1861_);
lean_dec_ref(v_a_1860_);
lean_dec(v_a_1859_);
lean_dec_ref(v_a_1858_);
lean_dec(v_a_1857_);
lean_dec_ref(v_a_1856_);
lean_dec(v_a_1855_);
return v_res_1863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(lean_object* v_e_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_1864_, v_a_1865_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___boxed(lean_object* v_e_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_){
_start:
{
lean_object* v_res_1892_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(v_e_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_);
v_res_1892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1892_, 0, _res.v0);
}
lean_dec(v_a_1890_);
lean_dec_ref(v_a_1889_);
lean_dec(v_a_1888_);
lean_dec_ref(v_a_1887_);
lean_dec(v_a_1886_);
lean_dec_ref(v_a_1885_);
lean_dec(v_a_1884_);
lean_dec_ref(v_a_1883_);
lean_dec(v_a_1882_);
lean_dec(v_a_1881_);
lean_dec(v_a_1880_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(lean_object* v_00_u03b2_1893_, lean_object* v_a_1894_, lean_object* v_x_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1894_, v_x_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___boxed(lean_object* v_00_u03b2_1897_, lean_object* v_a_1898_, lean_object* v_x_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(v_00_u03b2_1897_, v_a_1898_, v_x_1899_);
lean_dec(v_x_1899_);
lean_dec_ref(v_a_1898_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1(lean_object* v_00_u03b2_1901_, lean_object* v_data_1902_){
_start:
{
lean_object* v___x_1903_; 
v___x_1903_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(v_data_1902_);
return v___x_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1(lean_object* v_00_u03b2_1904_, lean_object* v_i_1905_, lean_object* v_source_1906_, lean_object* v_target_1907_){
_start:
{
lean_object* v___x_1908_; 
v___x_1908_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(v_i_1905_, v_source_1906_, v_target_1907_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_1909_, lean_object* v_x_1910_, lean_object* v_x_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_x_1910_, v_x_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(lean_object* v_x_1913_, lean_object* v_x_1914_){
_start:
{
if (!lean_is_scalar(v_x_1914_))
{
lean_object* v_key_1915_; lean_object* v_value_1916_; lean_object* v_tail_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1940_; 
v_key_1915_ = lean_ctor_get(v_x_1914_, 0);
v_value_1916_ = lean_ctor_get(v_x_1914_, 1);
v_tail_1917_ = lean_ctor_get(v_x_1914_, 2);
v_isSharedCheck_1940_ = !lean_is_exclusive(v_x_1914_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1919_ = v_x_1914_;
v_isShared_1920_ = v_isSharedCheck_1940_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_tail_1917_);
lean_inc(v_value_1916_);
lean_inc(v_key_1915_);
lean_dec(v_x_1914_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1940_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1921_; uint64_t v___x_1922_; uint64_t v___x_1923_; uint64_t v___x_1924_; uint64_t v_fold_1925_; uint64_t v___x_1926_; uint64_t v___x_1927_; uint64_t v___x_1928_; size_t v___x_1929_; size_t v___x_1930_; size_t v___x_1931_; size_t v___x_1932_; size_t v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1936_; 
v___x_1921_ = lean_array_get_size(v_x_1913_);
v___x_1922_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_key_1915_);
v___x_1923_ = 32ULL;
v___x_1924_ = lean_uint64_shift_right(v___x_1922_, v___x_1923_);
v_fold_1925_ = lean_uint64_xor(v___x_1922_, v___x_1924_);
v___x_1926_ = 16ULL;
v___x_1927_ = lean_uint64_shift_right(v_fold_1925_, v___x_1926_);
v___x_1928_ = lean_uint64_xor(v_fold_1925_, v___x_1927_);
v___x_1929_ = lean_uint64_to_usize(v___x_1928_);
v___x_1930_ = lean_usize_of_nat(v___x_1921_);
v___x_1931_ = ((size_t)1ULL);
v___x_1932_ = lean_usize_sub(v___x_1930_, v___x_1931_);
v___x_1933_ = lean_usize_land(v___x_1929_, v___x_1932_);
v___x_1934_ = lean_array_uget_borrowed(v_x_1913_, v___x_1933_);
lean_inc(v___x_1934_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 2, v___x_1934_);
v___x_1936_ = v___x_1919_;
goto v_reusejp_1935_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_key_1915_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v_value_1916_);
lean_ctor_set(v_reuseFailAlloc_1939_, 2, v___x_1934_);
v___x_1936_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1935_;
}
v_reusejp_1935_:
{
lean_object* v___x_1937_; 
v___x_1937_ = lean_array_uset(v_x_1913_, v___x_1933_, v___x_1936_);
v_x_1913_ = v___x_1937_;
v_x_1914_ = v_tail_1917_;
goto _start;
}
}
}
else
{
return v_x_1913_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(lean_object* v_i_1941_, lean_object* v_source_1942_, lean_object* v_target_1943_){
_start:
{
lean_object* v___x_1944_; uint8_t v___x_1945_; 
v___x_1944_ = lean_array_get_size(v_source_1942_);
v___x_1945_ = lean_nat_dec_lt(v_i_1941_, v___x_1944_);
if (v___x_1945_ == 0)
{
lean_dec_ref(v_source_1942_);
lean_dec(v_i_1941_);
return v_target_1943_;
}
else
{
lean_object* v_xs_1946_; lean_object* v_es_1947_; lean_object* v___x_1948_; lean_object* v_source_1949_; lean_object* v_target_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; 
v_xs_1946_ = lean_ensure_exclusive_array(v_source_1942_);
v_es_1947_ = lean_array_fget_borrowed(v_xs_1946_, v_i_1941_);
v___x_1948_ = lean_box(0);
v_source_1949_ = lean_array_fset_exclusive_no_dec(v_xs_1946_, v_i_1941_, v___x_1948_);
v_target_1950_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_target_1943_, v_es_1947_);
v___x_1951_ = lean_unsigned_to_nat(1u);
v___x_1952_ = lean_nat_add(v_i_1941_, v___x_1951_);
lean_dec(v_i_1941_);
v_i_1941_ = v___x_1952_;
v_source_1942_ = v_source_1949_;
v_target_1943_ = v_target_1950_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(lean_object* v_data_1954_){
_start:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v_nbuckets_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; 
v___x_1955_ = lean_array_get_size(v_data_1954_);
v___x_1956_ = lean_unsigned_to_nat(2u);
v_nbuckets_1957_ = lean_nat_mul(v___x_1955_, v___x_1956_);
v___x_1958_ = lean_unsigned_to_nat(0u);
v___x_1959_ = lean_box(0);
v___x_1960_ = lean_mk_array(v_nbuckets_1957_, v___x_1959_);
v___x_1961_ = lean_array_propagate_mark(v_data_1954_, v___x_1960_);
v___x_1962_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v___x_1958_, v_data_1954_, v___x_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(lean_object* v_a_1963_, lean_object* v_x_1964_){
_start:
{
if (!lean_is_scalar(v_x_1964_))
{
lean_object* v_key_1966_; lean_object* v_value_1967_; lean_object* v_tail_1968_; uint8_t v___x_1969_; 
v_key_1966_ = lean_ctor_get(v_x_1964_, 0);
v_value_1967_ = lean_ctor_get(v_x_1964_, 1);
v_tail_1968_ = lean_ctor_get(v_x_1964_, 2);
v___x_1969_ = l_Int_Internal_Linear_instBEqPoly_beq(v_key_1966_, v_a_1963_);
if (v___x_1969_ == 0)
{
v_x_1964_ = v_tail_1968_;
goto _start;
}
else
{
lean_object* v___x_1971_; 
lean_inc(v_value_1967_);
v___x_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1971_, 0, v_value_1967_);
return v___x_1971_;
}
}
else
{
lean_object* v___x_1965_; 
v___x_1965_ = lean_box(0);
return v___x_1965_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg___boxed(lean_object* v_a_1972_, lean_object* v_x_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_1972_, v_x_1973_);
lean_dec(v_x_1973_);
lean_dec_ref(v_a_1972_);
return v_res_1974_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(lean_object* v_lin_1975_, lean_object* v_a_1976_){
_start:
{
lean_object* v___x_1978_; lean_object* v_vars_1979_; lean_object* v_directions_1980_; lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_2033_; 
v___x_1978_ = lean_st_ref_take(v_a_1976_);
v_vars_1979_ = lean_ctor_get(v___x_1978_, 0);
v_directions_1980_ = lean_ctor_get(v___x_1978_, 1);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___x_1978_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_1982_ = v___x_1978_;
v_isShared_1983_ = v_isSharedCheck_2033_;
goto v_resetjp_1981_;
}
else
{
lean_inc(v_directions_1980_);
lean_inc(v_vars_1979_);
lean_dec(v___x_1978_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_2033_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
lean_object* v___y_1985_; lean_object* v___y_1986_; lean_object* v_size_1992_; lean_object* v_buckets_1993_; lean_object* v___x_1994_; uint64_t v___x_1995_; uint64_t v___x_1996_; uint64_t v___x_1997_; uint64_t v_fold_1998_; uint64_t v___x_1999_; uint64_t v___x_2000_; uint64_t v___x_2001_; size_t v___x_2002_; size_t v___x_2003_; size_t v___x_2004_; size_t v___x_2005_; size_t v___x_2006_; lean_object* v_bkt_2007_; lean_object* v___x_2008_; 
v_size_1992_ = lean_ctor_get(v_directions_1980_, 0);
v_buckets_1993_ = lean_ctor_get(v_directions_1980_, 1);
v___x_1994_ = lean_array_get_size(v_buckets_1993_);
v___x_1995_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_lin_1975_);
v___x_1996_ = 32ULL;
v___x_1997_ = lean_uint64_shift_right(v___x_1995_, v___x_1996_);
v_fold_1998_ = lean_uint64_xor(v___x_1995_, v___x_1997_);
v___x_1999_ = 16ULL;
v___x_2000_ = lean_uint64_shift_right(v_fold_1998_, v___x_1999_);
v___x_2001_ = lean_uint64_xor(v_fold_1998_, v___x_2000_);
v___x_2002_ = lean_uint64_to_usize(v___x_2001_);
v___x_2003_ = lean_usize_of_nat(v___x_1994_);
v___x_2004_ = ((size_t)1ULL);
v___x_2005_ = lean_usize_sub(v___x_2003_, v___x_2004_);
v___x_2006_ = lean_usize_land(v___x_2002_, v___x_2005_);
v_bkt_2007_ = lean_array_uget_borrowed(v_buckets_1993_, v___x_2006_);
v___x_2008_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_lin_1975_, v_bkt_2007_);
if (!lean_is_scalar(v___x_2008_))
{
lean_object* v_val_2032_; 
lean_dec_ref(v_lin_1975_);
v_val_2032_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_val_2032_);
lean_dec_ref_known(v___x_2008_, 1);
v___y_1985_ = v_directions_1980_;
v___y_1986_ = v_val_2032_;
goto v___jp_1984_;
}
else
{
lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2029_; 
lean_inc_ref(v_buckets_1993_);
lean_inc(v_size_1992_);
v_isSharedCheck_2029_ = !lean_is_exclusive(v_directions_1980_);
if (v_isSharedCheck_2029_ == 0)
{
lean_object* v_unused_2030_; lean_object* v_unused_2031_; 
v_unused_2030_ = lean_ctor_get(v_directions_1980_, 1);
lean_dec(v_unused_2030_);
v_unused_2031_ = lean_ctor_get(v_directions_1980_, 0);
lean_dec(v_unused_2031_);
v___x_2010_ = v_directions_1980_;
v_isShared_2011_ = v_isSharedCheck_2029_;
goto v_resetjp_2009_;
}
else
{
lean_dec(v_directions_1980_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2029_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2012_; lean_object* v_size_x27_2013_; lean_object* v___x_2014_; lean_object* v_buckets_x27_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; uint8_t v___x_2021_; 
v___x_2012_ = lean_unsigned_to_nat(1u);
v_size_x27_2013_ = lean_nat_add(v_size_1992_, v___x_2012_);
lean_inc(v_bkt_2007_);
lean_inc(v_size_1992_);
v___x_2014_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2014_, 0, v_lin_1975_);
lean_ctor_set(v___x_2014_, 1, v_size_1992_);
lean_ctor_set(v___x_2014_, 2, v_bkt_2007_);
v_buckets_x27_2015_ = lean_array_uset(v_buckets_1993_, v___x_2006_, v___x_2014_);
v___x_2016_ = lean_unsigned_to_nat(4u);
v___x_2017_ = lean_nat_mul(v_size_x27_2013_, v___x_2016_);
v___x_2018_ = lean_unsigned_to_nat(3u);
v___x_2019_ = lean_nat_div(v___x_2017_, v___x_2018_);
lean_dec(v___x_2017_);
v___x_2020_ = lean_array_get_size(v_buckets_x27_2015_);
v___x_2021_ = lean_nat_dec_le(v___x_2019_, v___x_2020_);
lean_dec(v___x_2019_);
if (v___x_2021_ == 0)
{
lean_object* v_val_2022_; lean_object* v___x_2024_; 
v_val_2022_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_buckets_x27_2015_);
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 1, v_val_2022_);
lean_ctor_set(v___x_2010_, 0, v_size_x27_2013_);
v___x_2024_ = v___x_2010_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v_size_x27_2013_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v_val_2022_);
v___x_2024_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
v___y_1985_ = v___x_2024_;
v___y_1986_ = v_size_1992_;
goto v___jp_1984_;
}
}
else
{
lean_object* v___x_2027_; 
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 1, v_buckets_x27_2015_);
lean_ctor_set(v___x_2010_, 0, v_size_x27_2013_);
v___x_2027_ = v___x_2010_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_size_x27_2013_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_buckets_x27_2015_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
v___y_1985_ = v___x_2027_;
v___y_1986_ = v_size_1992_;
goto v___jp_1984_;
}
}
}
}
v___jp_1984_:
{
lean_object* v___x_1988_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 1, v___y_1985_);
v___x_1988_ = v___x_1982_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1991_; 
v_reuseFailAlloc_1991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1991_, 0, v_vars_1979_);
lean_ctor_set(v_reuseFailAlloc_1991_, 1, v___y_1985_);
v___x_1988_ = v_reuseFailAlloc_1991_;
goto v_reusejp_1987_;
}
v_reusejp_1987_:
{
lean_object* v___x_1989_; uint8_t v_tag_1990_; 
v___x_1989_ = lean_st_ref_put(v_a_1976_, v___x_1988_);
v_tag_1990_ = 0;
struct lean_results_1 _res = {v___y_1986_, v_tag_1990_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg___boxed(lean_object* v_lin_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2034_, v_a_2035_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v_a_2035_);
return v_res_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(lean_object* v_lin_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2038_, v_a_2039_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___boxed(lean_object* v_lin_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v_res_2066_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(v_lin_2053_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_, v_a_2064_);
v_res_2066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2066_, 0, _res.v0);
}
lean_dec(v_a_2064_);
lean_dec_ref(v_a_2063_);
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_a_2058_);
lean_dec_ref(v_a_2057_);
lean_dec(v_a_2056_);
lean_dec(v_a_2055_);
lean_dec(v_a_2054_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(lean_object* v_00_u03b2_2067_, lean_object* v_a_2068_, lean_object* v_x_2069_){
_start:
{
lean_object* v___x_2070_; 
v___x_2070_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2068_, v_x_2069_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___boxed(lean_object* v_00_u03b2_2071_, lean_object* v_a_2072_, lean_object* v_x_2073_){
_start:
{
lean_object* v_res_2074_; 
v_res_2074_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(v_00_u03b2_2071_, v_a_2072_, v_x_2073_);
lean_dec(v_x_2073_);
lean_dec_ref(v_a_2072_);
return v_res_2074_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1(lean_object* v_00_u03b2_2075_, lean_object* v_data_2076_){
_start:
{
lean_object* v___x_2077_; 
v___x_2077_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_data_2076_);
return v___x_2077_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1(lean_object* v_00_u03b2_2078_, lean_object* v_i_2079_, lean_object* v_source_2080_, lean_object* v_target_2081_){
_start:
{
lean_object* v___x_2082_; 
v___x_2082_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v_i_2079_, v_source_2080_, v_target_2081_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2083_, lean_object* v_x_2084_, lean_object* v_x_2085_){
_start:
{
lean_object* v___x_2086_; 
v___x_2086_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_x_2084_, v_x_2085_);
return v___x_2086_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(lean_object* v_k_2087_, lean_object* v_t_2088_){
_start:
{
if (!lean_is_scalar(v_t_2088_))
{
lean_object* v_k_2089_; lean_object* v_l_2090_; lean_object* v_r_2091_; uint8_t v___x_2092_; 
v_k_2089_ = lean_ctor_get(v_t_2088_, 1);
v_l_2090_ = lean_ctor_get(v_t_2088_, 3);
v_r_2091_ = lean_ctor_get(v_t_2088_, 4);
v___x_2092_ = lean_nat_dec_lt(v_k_2087_, v_k_2089_);
if (v___x_2092_ == 0)
{
uint8_t v___x_2093_; 
v___x_2093_ = lean_nat_dec_eq(v_k_2087_, v_k_2089_);
if (v___x_2093_ == 0)
{
v_t_2088_ = v_r_2091_;
goto _start;
}
else
{
return v___x_2093_;
}
}
else
{
v_t_2088_ = v_l_2090_;
goto _start;
}
}
else
{
uint8_t v___x_2096_; 
v___x_2096_ = 0;
return v___x_2096_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg___boxed(lean_object* v_k_2097_, lean_object* v_t_2098_){
_start:
{
uint8_t v_res_2099_; lean_object* v_r_2100_; 
v_res_2099_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2097_, v_t_2098_);
lean_dec(v_t_2098_);
lean_dec(v_k_2097_);
v_r_2100_ = lean_box(v_res_2099_);
return v_r_2100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(lean_object* v_e_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
lean_object* v_e_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v_t_2154_; lean_object* v___y_2155_; lean_object* v___y_2156_; lean_object* v___y_2157_; lean_object* v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2165_; uint8_t v___x_2252_; 
v___x_2252_ = l_Lean_Expr_hasExprMVar(v_e_2126_);
if (v___x_2252_ == 0)
{
lean_inc_ref(v_e_2126_);
v_t_2154_ = v_e_2126_;
v___y_2155_ = v___y_2127_;
v___y_2156_ = v___y_2128_;
v___y_2157_ = v___y_2129_;
v___y_2158_ = v___y_2130_;
v___y_2159_ = v___y_2131_;
v___y_2160_ = v___y_2132_;
v___y_2161_ = v___y_2133_;
v___y_2162_ = v___y_2134_;
v___y_2163_ = v___y_2135_;
v___y_2164_ = v___y_2136_;
v___y_2165_ = v___y_2137_;
goto v___jp_2153_;
}
else
{
lean_object* v___y_2253_; uint8_t v___y_2254_; 
lean_inc_ref(v_e_2126_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2126_, v___y_2135_);
v___y_2253_ = _res.v0;
v___y_2254_ = _res.v1;
}
if (v___y_2254_ == 0)
{
v_t_2154_ = v___y_2253_;
v___y_2155_ = v___y_2127_;
v___y_2156_ = v___y_2128_;
v___y_2157_ = v___y_2129_;
v___y_2158_ = v___y_2130_;
v___y_2159_ = v___y_2131_;
v___y_2160_ = v___y_2132_;
v___y_2161_ = v___y_2133_;
v___y_2162_ = v___y_2134_;
v___y_2163_ = v___y_2135_;
v___y_2164_ = v___y_2136_;
v___y_2165_ = v___y_2137_;
goto v___jp_2153_;
}
else
{
uint8_t v_tag_2255_; 
lean_dec_ref(v_e_2126_);
v_tag_2255_ = 1;
struct lean_results_1 _res = {v___y_2253_, v_tag_2255_};
return _res;
}
}
v___jp_2139_:
{
lean_object* v___y_2148_; uint8_t v___y_2149_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v___y_2148_ = _res.v0;
v___y_2149_ = _res.v1;
}
if (v___y_2149_ == 0)
{
lean_object* v___x_2150_; uint8_t v_tag_2151_; 
v___x_2150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2150_, 0, v___y_2148_);
v_tag_2151_ = 0;
struct lean_results_1 _res = {v___x_2150_, v_tag_2151_};
return _res;
}
else
{
uint8_t v_tag_2152_; 
v_tag_2152_ = 1;
struct lean_results_1 _res = {v___y_2148_, v_tag_2152_};
return _res;
}
}
v___jp_2153_:
{
lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = l_Lean_Expr_cleanupAnnotations(v_t_2154_);
lean_dec_ref(v_t_2154_);
v___x_2167_ = l_Lean_Expr_isApp(v___x_2166_);
if (v___x_2167_ == 0)
{
lean_dec_ref(v___x_2166_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2166_);
v___x_2169_ = l_Lean_Expr_isApp(v___x_2168_);
if (v___x_2169_ == 0)
{
lean_dec_ref(v___x_2168_);
lean_dec_ref(v___x_2166_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2168_);
v___x_2171_ = l_Lean_Expr_isApp(v___x_2170_);
if (v___x_2171_ == 0)
{
lean_dec_ref(v___x_2170_);
lean_dec_ref(v___x_2168_);
lean_dec_ref(v___x_2166_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v_arg_2172_; lean_object* v_arg_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; uint8_t v___x_2176_; 
v_arg_2172_ = lean_ctor_get(v___x_2166_, 1);
lean_inc_ref(v_arg_2172_);
lean_dec_ref(v___x_2166_);
v_arg_2173_ = lean_ctor_get(v___x_2168_, 1);
lean_inc_ref(v_arg_2173_);
lean_dec_ref(v___x_2168_);
v___x_2174_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2170_);
v___x_2175_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2));
v___x_2176_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2175_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; uint8_t v___x_2178_; 
v___x_2177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5));
v___x_2178_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2177_);
if (v___x_2178_ == 0)
{
uint8_t v___x_2179_; 
v___x_2179_ = l_Lean_Expr_isApp(v___x_2174_);
if (v___x_2179_ == 0)
{
lean_dec_ref(v___x_2174_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v___x_2170_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___x_2180_; uint8_t v___x_2181_; 
v___x_2180_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2174_);
lean_dec_ref(v___x_2174_);
v___x_2181_ = l_Lean_Expr_isApp(v___x_2180_);
if (v___x_2181_ == 0)
{
lean_dec_ref(v___x_2180_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v___x_2170_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___x_2182_; uint8_t v___x_2183_; 
v___x_2182_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2180_);
lean_dec_ref(v___x_2180_);
v___x_2183_ = l_Lean_Expr_isApp(v___x_2182_);
if (v___x_2183_ == 0)
{
lean_dec_ref(v___x_2182_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v___x_2170_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v_arg_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; uint8_t v___x_2187_; 
v_arg_2184_ = lean_ctor_get(v___x_2170_, 1);
lean_inc_ref(v_arg_2184_);
lean_dec_ref(v___x_2170_);
v___x_2185_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2182_);
lean_dec_ref(v___x_2182_);
v___x_2186_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8));
v___x_2187_ = l_Lean_Expr_isConstOf(v___x_2185_, v___x_2186_);
if (v___x_2187_ == 0)
{
lean_object* v___x_2188_; uint8_t v___x_2189_; 
v___x_2188_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11));
v___x_2189_ = l_Lean_Expr_isConstOf(v___x_2185_, v___x_2188_);
if (v___x_2189_ == 0)
{
lean_object* v___x_2190_; uint8_t v___x_2191_; 
v___x_2190_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14));
v___x_2191_ = l_Lean_Expr_isConstOf(v___x_2185_, v___x_2190_);
lean_dec_ref(v___x_2185_);
if (v___x_2191_ == 0)
{
lean_dec_ref(v_arg_2184_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___y_2192_; uint8_t v___y_2193_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_2184_, v___y_2163_);
v___y_2192_ = _res.v0;
v___y_2193_ = _res.v1;
}
if (v___y_2193_ == 0)
{
uint8_t v___x_2194_; 
v___x_2194_ = lean_unbox(v___y_2192_);
lean_dec(v___y_2192_);
if (v___x_2194_ == 0)
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___y_2195_; uint8_t v___y_2196_; 
lean_dec_ref(v_e_2126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2173_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2195_ = _res.v0;
v___y_2196_ = _res.v1;
}
if (v___y_2196_ == 0)
{
lean_object* v___y_2197_; uint8_t v___y_2198_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2172_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2197_ = _res.v0;
v___y_2198_ = _res.v1;
}
if (v___y_2198_ == 0)
{
lean_object* v___x_2199_; uint8_t v_tag_2200_; 
v___x_2199_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2199_, 0, v___y_2195_);
lean_ctor_set(v___x_2199_, 1, v___y_2197_);
v_tag_2200_ = 0;
struct lean_results_1 _res = {v___x_2199_, v_tag_2200_};
return _res;
}
else
{
lean_dec(v___y_2195_);
struct lean_results_1 _res = {v___y_2197_, v___y_2198_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2172_);
struct lean_results_1 _res = {v___y_2195_, v___y_2196_};
return _res;
}
}
}
else
{
uint8_t v_tag_2201_; 
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v_e_2126_);
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2192_, v_tag_2201_};
return _res;
}
}
}
else
{
lean_object* v___y_2202_; uint8_t v___y_2203_; 
lean_dec_ref(v___x_2185_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_arg_2184_, v___y_2163_);
v___y_2202_ = _res.v0;
v___y_2203_ = _res.v1;
}
if (v___y_2203_ == 0)
{
uint8_t v___x_2204_; 
v___x_2204_ = lean_unbox(v___y_2202_);
lean_dec(v___y_2202_);
if (v___x_2204_ == 0)
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___y_2205_; uint8_t v___y_2206_; 
lean_dec_ref(v_e_2126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2173_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2205_ = _res.v0;
v___y_2206_ = _res.v1;
}
if (v___y_2206_ == 0)
{
lean_object* v___y_2207_; uint8_t v___y_2208_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2172_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2207_ = _res.v0;
v___y_2208_ = _res.v1;
}
if (v___y_2208_ == 0)
{
lean_object* v___x_2209_; uint8_t v_tag_2210_; 
v___x_2209_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___y_2205_);
lean_ctor_set(v___x_2209_, 1, v___y_2207_);
v_tag_2210_ = 0;
struct lean_results_1 _res = {v___x_2209_, v_tag_2210_};
return _res;
}
else
{
lean_dec(v___y_2205_);
struct lean_results_1 _res = {v___y_2207_, v___y_2208_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2172_);
struct lean_results_1 _res = {v___y_2205_, v___y_2206_};
return _res;
}
}
}
else
{
uint8_t v_tag_2211_; 
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v_e_2126_);
v_tag_2211_ = 1;
struct lean_results_1 _res = {v___y_2202_, v_tag_2211_};
return _res;
}
}
}
else
{
lean_object* v___y_2212_; uint8_t v___y_2213_; 
lean_dec_ref(v___x_2185_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_2184_, v___y_2163_);
v___y_2212_ = _res.v0;
v___y_2213_ = _res.v1;
}
if (v___y_2213_ == 0)
{
uint8_t v___x_2214_; 
v___x_2214_ = lean_unbox(v___y_2212_);
lean_dec(v___y_2212_);
if (v___x_2214_ == 0)
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___y_2215_; uint8_t v___y_2216_; 
lean_inc_ref(v_arg_2173_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_arg_2173_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2215_ = _res.v0;
v___y_2216_ = _res.v1;
}
if (v___y_2216_ == 0)
{
if (!lean_is_scalar(v___y_2215_))
{
lean_object* v_val_2225_; lean_object* v___y_2226_; uint8_t v___y_2227_; 
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_e_2126_);
v_val_2225_ = lean_ctor_get(v___y_2215_, 0);
lean_inc(v_val_2225_);
lean_dec_ref_known(v___y_2215_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2172_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2226_ = _res.v0;
v___y_2227_ = _res.v1;
}
if (v___y_2227_ == 0)
{
lean_object* v___x_2228_; uint8_t v_tag_2229_; 
v___x_2228_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2228_, 0, v_val_2225_);
lean_ctor_set(v___x_2228_, 1, v___y_2226_);
v_tag_2229_ = 0;
struct lean_results_1 _res = {v___x_2228_, v_tag_2229_};
return _res;
}
else
{
lean_dec(v_val_2225_);
struct lean_results_1 _res = {v___y_2226_, v___y_2227_};
return _res;
}
}
else
{
lean_object* v___y_2217_; uint8_t v___y_2218_; 
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_arg_2172_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
if (!lean_is_scalar(v___y_2217_))
{
lean_object* v_val_2219_; lean_object* v___y_2220_; uint8_t v___y_2221_; 
lean_dec_ref(v_e_2126_);
v_val_2219_ = lean_ctor_get(v___y_2217_, 0);
lean_inc(v_val_2219_);
lean_dec_ref_known(v___y_2217_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2173_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
if (v___y_2221_ == 0)
{
lean_object* v___x_2222_; uint8_t v_tag_2223_; 
v___x_2222_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2222_, 0, v___y_2220_);
lean_ctor_set(v___x_2222_, 1, v_val_2219_);
v_tag_2223_ = 0;
struct lean_results_1 _res = {v___x_2222_, v_tag_2223_};
return _res;
}
else
{
lean_dec(v_val_2219_);
struct lean_results_1 _res = {v___y_2220_, v___y_2221_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2173_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
}
else
{
uint8_t v_tag_2224_; 
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_e_2126_);
v_tag_2224_ = 1;
struct lean_results_1 _res = {v___y_2217_, v_tag_2224_};
return _res;
}
}
}
else
{
uint8_t v_tag_2230_; 
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v_e_2126_);
v_tag_2230_ = 1;
struct lean_results_1 _res = {v___y_2215_, v_tag_2230_};
return _res;
}
}
}
else
{
uint8_t v_tag_2231_; 
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v_e_2126_);
v_tag_2231_ = 1;
struct lean_results_1 _res = {v___y_2212_, v_tag_2231_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_2232_; uint8_t v___y_2233_; 
lean_dec_ref(v___x_2174_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v___x_2170_);
lean_inc_ref(v_e_2126_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_e_2126_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
if (v___y_2233_ == 0)
{
if (lean_obj_tag(v___y_2232_) == 1)
{
lean_object* v_val_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2242_; 
lean_dec_ref(v_e_2126_);
v_val_2234_ = lean_ctor_get(v___y_2232_, 0);
v_isSharedCheck_2242_ = !lean_is_exclusive(v___y_2232_);
if (v_isSharedCheck_2242_ == 0)
{
v___x_2236_ = v___y_2232_;
v_isShared_2237_ = v_isSharedCheck_2242_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_val_2234_);
lean_dec(v___y_2232_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2242_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2239_; 
if (v_isShared_2237_ == 0)
{
lean_ctor_set_tag(v___x_2236_, 0);
v___x_2239_ = v___x_2236_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_val_2234_);
v___x_2239_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
uint8_t v_tag_2240_; 
v_tag_2240_ = 0;
struct lean_results_1 _res = {v___x_2239_, v_tag_2240_};
return _res;
}
}
}
else
{
lean_dec(v___y_2232_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
}
else
{
uint8_t v_tag_2243_; 
lean_dec_ref(v_e_2126_);
v_tag_2243_ = 1;
struct lean_results_1 _res = {v___y_2232_, v_tag_2243_};
return _res;
}
}
}
else
{
lean_object* v___y_2244_; uint8_t v___y_2245_; 
lean_dec_ref(v___x_2174_);
lean_dec_ref(v___x_2170_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNegInt___redArg(v_arg_2173_, v___y_2163_);
v___y_2244_ = _res.v0;
v___y_2245_ = _res.v1;
}
if (v___y_2245_ == 0)
{
uint8_t v___x_2246_; 
v___x_2246_ = lean_unbox(v___y_2244_);
lean_dec(v___y_2244_);
if (v___x_2246_ == 0)
{
lean_dec_ref(v_arg_2172_);
v_e_2140_ = v_e_2126_;
v___y_2141_ = v___y_2155_;
v___y_2142_ = v___y_2160_;
v___y_2143_ = v___y_2161_;
v___y_2144_ = v___y_2162_;
v___y_2145_ = v___y_2163_;
v___y_2146_ = v___y_2164_;
v___y_2147_ = v___y_2165_;
goto v___jp_2139_;
}
else
{
lean_object* v___y_2247_; uint8_t v___y_2248_; 
lean_dec_ref(v_e_2126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2172_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
if (v___y_2248_ == 0)
{
lean_object* v___x_2249_; uint8_t v_tag_2250_; 
v___x_2249_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2249_, 0, v___y_2247_);
v_tag_2250_ = 0;
struct lean_results_1 _res = {v___x_2249_, v_tag_2250_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2247_, v___y_2248_};
return _res;
}
}
}
else
{
uint8_t v_tag_2251_; 
lean_dec_ref(v_arg_2172_);
lean_dec_ref(v_e_2126_);
v_tag_2251_ = 1;
struct lean_results_1 _res = {v___y_2244_, v_tag_2251_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___boxed(lean_object* v_e_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_){
_start:
{
lean_object* v_res_2269_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_, v___y_2267_);
v_res_2269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2269_, 0, _res.v0);
}
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
lean_dec(v___y_2265_);
lean_dec_ref(v___y_2264_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec(v___y_2258_);
lean_dec(v___y_2257_);
return v_res_2269_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(lean_object* v_k_2270_, lean_object* v_v_2271_, lean_object* v_t_2272_){
_start:
{
if (!lean_is_scalar(v_t_2272_))
{
lean_object* v_size_2273_; lean_object* v_k_2274_; lean_object* v_v_2275_; lean_object* v_l_2276_; lean_object* v_r_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2540_; 
v_size_2273_ = lean_ctor_get(v_t_2272_, 0);
v_k_2274_ = lean_ctor_get(v_t_2272_, 1);
v_v_2275_ = lean_ctor_get(v_t_2272_, 2);
v_l_2276_ = lean_ctor_get(v_t_2272_, 3);
v_r_2277_ = lean_ctor_get(v_t_2272_, 4);
v_isSharedCheck_2540_ = !lean_is_exclusive(v_t_2272_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2279_ = v_t_2272_;
v_isShared_2280_ = v_isSharedCheck_2540_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_r_2277_);
lean_inc(v_l_2276_);
lean_inc(v_v_2275_);
lean_inc(v_k_2274_);
lean_inc(v_size_2273_);
lean_dec(v_t_2272_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2540_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
uint8_t v___x_2281_; 
v___x_2281_ = lean_nat_dec_lt(v_k_2270_, v_k_2274_);
if (v___x_2281_ == 0)
{
uint8_t v___x_2282_; 
v___x_2282_ = lean_nat_dec_eq(v_k_2270_, v_k_2274_);
if (v___x_2282_ == 0)
{
lean_object* v_impl_2283_; lean_object* v___x_2284_; 
lean_dec(v_size_2273_);
v_impl_2283_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2270_, v_v_2271_, v_r_2277_);
v___x_2284_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2276_))
{
lean_object* v_size_2285_; lean_object* v_size_2286_; lean_object* v_k_2287_; lean_object* v_v_2288_; lean_object* v_l_2289_; lean_object* v_r_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; uint8_t v___x_2293_; 
v_size_2285_ = lean_ctor_get(v_l_2276_, 0);
v_size_2286_ = lean_ctor_get(v_impl_2283_, 0);
v_k_2287_ = lean_ctor_get(v_impl_2283_, 1);
v_v_2288_ = lean_ctor_get(v_impl_2283_, 2);
v_l_2289_ = lean_ctor_get(v_impl_2283_, 3);
lean_inc(v_l_2289_);
v_r_2290_ = lean_ctor_get(v_impl_2283_, 4);
v___x_2291_ = lean_unsigned_to_nat(3u);
v___x_2292_ = lean_nat_mul(v___x_2291_, v_size_2285_);
v___x_2293_ = lean_nat_dec_lt(v___x_2292_, v_size_2286_);
lean_dec(v___x_2292_);
if (v___x_2293_ == 0)
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2297_; 
lean_dec(v_l_2289_);
v___x_2294_ = lean_nat_add(v___x_2284_, v_size_2285_);
v___x_2295_ = lean_nat_add(v___x_2294_, v_size_2286_);
lean_dec(v___x_2294_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_impl_2283_);
lean_ctor_set(v___x_2279_, 0, v___x_2295_);
v___x_2297_ = v___x_2279_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v___x_2295_);
lean_ctor_set(v_reuseFailAlloc_2298_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2298_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2298_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2298_, 4, v_impl_2283_);
v___x_2297_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
return v___x_2297_;
}
}
else
{
lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2353_; 
lean_inc(v_r_2290_);
lean_inc(v_v_2288_);
lean_inc(v_k_2287_);
lean_inc(v_size_2286_);
v_isSharedCheck_2353_ = !lean_is_exclusive(v_impl_2283_);
if (v_isSharedCheck_2353_ == 0)
{
lean_object* v_unused_2354_; lean_object* v_unused_2355_; lean_object* v_unused_2356_; lean_object* v_unused_2357_; lean_object* v_unused_2358_; 
v_unused_2354_ = lean_ctor_get(v_impl_2283_, 4);
lean_dec(v_unused_2354_);
v_unused_2355_ = lean_ctor_get(v_impl_2283_, 3);
lean_dec(v_unused_2355_);
v_unused_2356_ = lean_ctor_get(v_impl_2283_, 2);
lean_dec(v_unused_2356_);
v_unused_2357_ = lean_ctor_get(v_impl_2283_, 1);
lean_dec(v_unused_2357_);
v_unused_2358_ = lean_ctor_get(v_impl_2283_, 0);
lean_dec(v_unused_2358_);
v___x_2300_ = v_impl_2283_;
v_isShared_2301_ = v_isSharedCheck_2353_;
goto v_resetjp_2299_;
}
else
{
lean_dec(v_impl_2283_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2353_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v_size_2302_; lean_object* v_k_2303_; lean_object* v_v_2304_; lean_object* v_l_2305_; lean_object* v_r_2306_; lean_object* v_size_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; uint8_t v___x_2310_; 
v_size_2302_ = lean_ctor_get(v_l_2289_, 0);
v_k_2303_ = lean_ctor_get(v_l_2289_, 1);
v_v_2304_ = lean_ctor_get(v_l_2289_, 2);
v_l_2305_ = lean_ctor_get(v_l_2289_, 3);
v_r_2306_ = lean_ctor_get(v_l_2289_, 4);
v_size_2307_ = lean_ctor_get(v_r_2290_, 0);
v___x_2308_ = lean_unsigned_to_nat(2u);
v___x_2309_ = lean_nat_mul(v___x_2308_, v_size_2307_);
v___x_2310_ = lean_nat_dec_lt(v_size_2302_, v___x_2309_);
lean_dec(v___x_2309_);
if (v___x_2310_ == 0)
{
lean_object* v___x_2312_; uint8_t v_isShared_2313_; uint8_t v_isSharedCheck_2338_; 
lean_inc(v_r_2306_);
lean_inc(v_l_2305_);
lean_inc(v_v_2304_);
lean_inc(v_k_2303_);
v_isSharedCheck_2338_ = !lean_is_exclusive(v_l_2289_);
if (v_isSharedCheck_2338_ == 0)
{
lean_object* v_unused_2339_; lean_object* v_unused_2340_; lean_object* v_unused_2341_; lean_object* v_unused_2342_; lean_object* v_unused_2343_; 
v_unused_2339_ = lean_ctor_get(v_l_2289_, 4);
lean_dec(v_unused_2339_);
v_unused_2340_ = lean_ctor_get(v_l_2289_, 3);
lean_dec(v_unused_2340_);
v_unused_2341_ = lean_ctor_get(v_l_2289_, 2);
lean_dec(v_unused_2341_);
v_unused_2342_ = lean_ctor_get(v_l_2289_, 1);
lean_dec(v_unused_2342_);
v_unused_2343_ = lean_ctor_get(v_l_2289_, 0);
lean_dec(v_unused_2343_);
v___x_2312_ = v_l_2289_;
v_isShared_2313_ = v_isSharedCheck_2338_;
goto v_resetjp_2311_;
}
else
{
lean_dec(v_l_2289_);
v___x_2312_ = lean_box(0);
v_isShared_2313_ = v_isSharedCheck_2338_;
goto v_resetjp_2311_;
}
v_resetjp_2311_:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___y_2317_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v___y_2328_; 
v___x_2314_ = lean_nat_add(v___x_2284_, v_size_2285_);
v___x_2315_ = lean_nat_add(v___x_2314_, v_size_2286_);
lean_dec(v_size_2286_);
if (!lean_is_scalar(v_l_2305_))
{
lean_object* v_size_2336_; 
v_size_2336_ = lean_ctor_get(v_l_2305_, 0);
lean_inc(v_size_2336_);
v___y_2328_ = v_size_2336_;
goto v___jp_2327_;
}
else
{
lean_object* v___x_2337_; 
v___x_2337_ = lean_unsigned_to_nat(0u);
v___y_2328_ = v___x_2337_;
goto v___jp_2327_;
}
v___jp_2316_:
{
lean_object* v___x_2320_; lean_object* v___x_2322_; 
v___x_2320_ = lean_nat_add(v___y_2318_, v___y_2319_);
lean_dec(v___y_2319_);
lean_dec(v___y_2318_);
if (v_isShared_2313_ == 0)
{
lean_ctor_set(v___x_2312_, 4, v_r_2290_);
lean_ctor_set(v___x_2312_, 3, v_r_2306_);
lean_ctor_set(v___x_2312_, 2, v_v_2288_);
lean_ctor_set(v___x_2312_, 1, v_k_2287_);
lean_ctor_set(v___x_2312_, 0, v___x_2320_);
v___x_2322_ = v___x_2312_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v___x_2320_);
lean_ctor_set(v_reuseFailAlloc_2326_, 1, v_k_2287_);
lean_ctor_set(v_reuseFailAlloc_2326_, 2, v_v_2288_);
lean_ctor_set(v_reuseFailAlloc_2326_, 3, v_r_2306_);
lean_ctor_set(v_reuseFailAlloc_2326_, 4, v_r_2290_);
v___x_2322_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
lean_object* v___x_2324_; 
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 4, v___x_2322_);
lean_ctor_set(v___x_2300_, 3, v___y_2317_);
lean_ctor_set(v___x_2300_, 2, v_v_2304_);
lean_ctor_set(v___x_2300_, 1, v_k_2303_);
lean_ctor_set(v___x_2300_, 0, v___x_2315_);
v___x_2324_ = v___x_2300_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2315_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_k_2303_);
lean_ctor_set(v_reuseFailAlloc_2325_, 2, v_v_2304_);
lean_ctor_set(v_reuseFailAlloc_2325_, 3, v___y_2317_);
lean_ctor_set(v_reuseFailAlloc_2325_, 4, v___x_2322_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
v___jp_2327_:
{
lean_object* v___x_2329_; lean_object* v___x_2331_; 
v___x_2329_ = lean_nat_add(v___x_2314_, v___y_2328_);
lean_dec(v___y_2328_);
lean_dec(v___x_2314_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_l_2305_);
lean_ctor_set(v___x_2279_, 0, v___x_2329_);
v___x_2331_ = v___x_2279_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v___x_2329_);
lean_ctor_set(v_reuseFailAlloc_2335_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2335_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2335_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2335_, 4, v_l_2305_);
v___x_2331_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2330_;
}
v_reusejp_2330_:
{
lean_object* v___x_2332_; 
v___x_2332_ = lean_nat_add(v___x_2284_, v_size_2307_);
if (!lean_is_scalar(v_r_2306_))
{
lean_object* v_size_2333_; 
v_size_2333_ = lean_ctor_get(v_r_2306_, 0);
lean_inc(v_size_2333_);
v___y_2317_ = v___x_2331_;
v___y_2318_ = v___x_2332_;
v___y_2319_ = v_size_2333_;
goto v___jp_2316_;
}
else
{
lean_object* v___x_2334_; 
v___x_2334_ = lean_unsigned_to_nat(0u);
v___y_2317_ = v___x_2331_;
v___y_2318_ = v___x_2332_;
v___y_2319_ = v___x_2334_;
goto v___jp_2316_;
}
}
}
}
}
else
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2348_; 
v___x_2344_ = lean_nat_add(v___x_2284_, v_size_2285_);
v___x_2345_ = lean_nat_add(v___x_2344_, v_size_2286_);
lean_dec(v_size_2286_);
v___x_2346_ = lean_nat_add(v___x_2344_, v_size_2302_);
lean_dec(v___x_2344_);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 4, v_l_2289_);
lean_ctor_set(v___x_2300_, 3, v_l_2276_);
lean_ctor_set(v___x_2300_, 2, v_v_2275_);
lean_ctor_set(v___x_2300_, 1, v_k_2274_);
lean_ctor_set(v___x_2300_, 0, v___x_2346_);
v___x_2348_ = v___x_2300_;
goto v_reusejp_2347_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v___x_2346_);
lean_ctor_set(v_reuseFailAlloc_2352_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2352_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2352_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2352_, 4, v_l_2289_);
v___x_2348_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2347_;
}
v_reusejp_2347_:
{
lean_object* v___x_2350_; 
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_r_2290_);
lean_ctor_set(v___x_2279_, 3, v___x_2348_);
lean_ctor_set(v___x_2279_, 2, v_v_2288_);
lean_ctor_set(v___x_2279_, 1, v_k_2287_);
lean_ctor_set(v___x_2279_, 0, v___x_2345_);
v___x_2350_ = v___x_2279_;
goto v_reusejp_2349_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v___x_2345_);
lean_ctor_set(v_reuseFailAlloc_2351_, 1, v_k_2287_);
lean_ctor_set(v_reuseFailAlloc_2351_, 2, v_v_2288_);
lean_ctor_set(v_reuseFailAlloc_2351_, 3, v___x_2348_);
lean_ctor_set(v_reuseFailAlloc_2351_, 4, v_r_2290_);
v___x_2350_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2349_;
}
v_reusejp_2349_:
{
return v___x_2350_;
}
}
}
}
}
}
else
{
lean_object* v_l_2359_; 
v_l_2359_ = lean_ctor_get(v_impl_2283_, 3);
lean_inc(v_l_2359_);
if (!lean_is_scalar(v_l_2359_))
{
lean_object* v_r_2360_; lean_object* v_k_2361_; lean_object* v_v_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2385_; 
v_r_2360_ = lean_ctor_get(v_impl_2283_, 4);
v_k_2361_ = lean_ctor_get(v_impl_2283_, 1);
v_v_2362_ = lean_ctor_get(v_impl_2283_, 2);
v_isSharedCheck_2385_ = !lean_is_exclusive(v_impl_2283_);
if (v_isSharedCheck_2385_ == 0)
{
lean_object* v_unused_2386_; lean_object* v_unused_2387_; 
v_unused_2386_ = lean_ctor_get(v_impl_2283_, 3);
lean_dec(v_unused_2386_);
v_unused_2387_ = lean_ctor_get(v_impl_2283_, 0);
lean_dec(v_unused_2387_);
v___x_2364_ = v_impl_2283_;
v_isShared_2365_ = v_isSharedCheck_2385_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_r_2360_);
lean_inc(v_v_2362_);
lean_inc(v_k_2361_);
lean_dec(v_impl_2283_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2385_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v_k_2366_; lean_object* v_v_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2381_; 
v_k_2366_ = lean_ctor_get(v_l_2359_, 1);
v_v_2367_ = lean_ctor_get(v_l_2359_, 2);
v_isSharedCheck_2381_ = !lean_is_exclusive(v_l_2359_);
if (v_isSharedCheck_2381_ == 0)
{
lean_object* v_unused_2382_; lean_object* v_unused_2383_; lean_object* v_unused_2384_; 
v_unused_2382_ = lean_ctor_get(v_l_2359_, 4);
lean_dec(v_unused_2382_);
v_unused_2383_ = lean_ctor_get(v_l_2359_, 3);
lean_dec(v_unused_2383_);
v_unused_2384_ = lean_ctor_get(v_l_2359_, 0);
lean_dec(v_unused_2384_);
v___x_2369_ = v_l_2359_;
v_isShared_2370_ = v_isSharedCheck_2381_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_v_2367_);
lean_inc(v_k_2366_);
lean_dec(v_l_2359_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2381_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; lean_object* v___x_2373_; 
v___x_2371_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2360_, 2);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 4, v_r_2360_);
lean_ctor_set(v___x_2369_, 3, v_r_2360_);
lean_ctor_set(v___x_2369_, 2, v_v_2275_);
lean_ctor_set(v___x_2369_, 1, v_k_2274_);
lean_ctor_set(v___x_2369_, 0, v___x_2284_);
v___x_2373_ = v___x_2369_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2380_; 
v_reuseFailAlloc_2380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2380_, 0, v___x_2284_);
lean_ctor_set(v_reuseFailAlloc_2380_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2380_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2380_, 3, v_r_2360_);
lean_ctor_set(v_reuseFailAlloc_2380_, 4, v_r_2360_);
v___x_2373_ = v_reuseFailAlloc_2380_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
lean_object* v___x_2375_; 
lean_inc(v_r_2360_);
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 3, v_r_2360_);
lean_ctor_set(v___x_2364_, 0, v___x_2284_);
v___x_2375_ = v___x_2364_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v___x_2284_);
lean_ctor_set(v_reuseFailAlloc_2379_, 1, v_k_2361_);
lean_ctor_set(v_reuseFailAlloc_2379_, 2, v_v_2362_);
lean_ctor_set(v_reuseFailAlloc_2379_, 3, v_r_2360_);
lean_ctor_set(v_reuseFailAlloc_2379_, 4, v_r_2360_);
v___x_2375_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
lean_object* v___x_2377_; 
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v___x_2375_);
lean_ctor_set(v___x_2279_, 3, v___x_2373_);
lean_ctor_set(v___x_2279_, 2, v_v_2367_);
lean_ctor_set(v___x_2279_, 1, v_k_2366_);
lean_ctor_set(v___x_2279_, 0, v___x_2371_);
v___x_2377_ = v___x_2279_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v___x_2371_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_k_2366_);
lean_ctor_set(v_reuseFailAlloc_2378_, 2, v_v_2367_);
lean_ctor_set(v_reuseFailAlloc_2378_, 3, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2378_, 4, v___x_2375_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
}
}
}
else
{
lean_object* v_r_2388_; 
v_r_2388_ = lean_ctor_get(v_impl_2283_, 4);
lean_inc(v_r_2388_);
if (!lean_is_scalar(v_r_2388_))
{
lean_object* v_k_2389_; lean_object* v_v_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2401_; 
v_k_2389_ = lean_ctor_get(v_impl_2283_, 1);
v_v_2390_ = lean_ctor_get(v_impl_2283_, 2);
v_isSharedCheck_2401_ = !lean_is_exclusive(v_impl_2283_);
if (v_isSharedCheck_2401_ == 0)
{
lean_object* v_unused_2402_; lean_object* v_unused_2403_; lean_object* v_unused_2404_; 
v_unused_2402_ = lean_ctor_get(v_impl_2283_, 4);
lean_dec(v_unused_2402_);
v_unused_2403_ = lean_ctor_get(v_impl_2283_, 3);
lean_dec(v_unused_2403_);
v_unused_2404_ = lean_ctor_get(v_impl_2283_, 0);
lean_dec(v_unused_2404_);
v___x_2392_ = v_impl_2283_;
v_isShared_2393_ = v_isSharedCheck_2401_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_v_2390_);
lean_inc(v_k_2389_);
lean_dec(v_impl_2283_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2401_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2394_; lean_object* v___x_2396_; 
v___x_2394_ = lean_unsigned_to_nat(3u);
if (v_isShared_2393_ == 0)
{
lean_ctor_set(v___x_2392_, 4, v_l_2359_);
lean_ctor_set(v___x_2392_, 2, v_v_2275_);
lean_ctor_set(v___x_2392_, 1, v_k_2274_);
lean_ctor_set(v___x_2392_, 0, v___x_2284_);
v___x_2396_ = v___x_2392_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2284_);
lean_ctor_set(v_reuseFailAlloc_2400_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2400_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2400_, 3, v_l_2359_);
lean_ctor_set(v_reuseFailAlloc_2400_, 4, v_l_2359_);
v___x_2396_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
lean_object* v___x_2398_; 
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_r_2388_);
lean_ctor_set(v___x_2279_, 3, v___x_2396_);
lean_ctor_set(v___x_2279_, 2, v_v_2390_);
lean_ctor_set(v___x_2279_, 1, v_k_2389_);
lean_ctor_set(v___x_2279_, 0, v___x_2394_);
v___x_2398_ = v___x_2279_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2399_, 0, v___x_2394_);
lean_ctor_set(v_reuseFailAlloc_2399_, 1, v_k_2389_);
lean_ctor_set(v_reuseFailAlloc_2399_, 2, v_v_2390_);
lean_ctor_set(v_reuseFailAlloc_2399_, 3, v___x_2396_);
lean_ctor_set(v_reuseFailAlloc_2399_, 4, v_r_2388_);
v___x_2398_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
return v___x_2398_;
}
}
}
}
else
{
lean_object* v___x_2405_; lean_object* v___x_2407_; 
v___x_2405_ = lean_unsigned_to_nat(2u);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_impl_2283_);
lean_ctor_set(v___x_2279_, 3, v_r_2388_);
lean_ctor_set(v___x_2279_, 0, v___x_2405_);
v___x_2407_ = v___x_2279_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v___x_2405_);
lean_ctor_set(v_reuseFailAlloc_2408_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2408_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2408_, 3, v_r_2388_);
lean_ctor_set(v_reuseFailAlloc_2408_, 4, v_impl_2283_);
v___x_2407_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2406_;
}
v_reusejp_2406_:
{
return v___x_2407_;
}
}
}
}
}
else
{
lean_object* v___x_2410_; 
lean_dec(v_v_2275_);
lean_dec(v_k_2274_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 2, v_v_2271_);
lean_ctor_set(v___x_2279_, 1, v_k_2270_);
v___x_2410_ = v___x_2279_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2411_; 
v_reuseFailAlloc_2411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2411_, 0, v_size_2273_);
lean_ctor_set(v_reuseFailAlloc_2411_, 1, v_k_2270_);
lean_ctor_set(v_reuseFailAlloc_2411_, 2, v_v_2271_);
lean_ctor_set(v_reuseFailAlloc_2411_, 3, v_l_2276_);
lean_ctor_set(v_reuseFailAlloc_2411_, 4, v_r_2277_);
v___x_2410_ = v_reuseFailAlloc_2411_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
return v___x_2410_;
}
}
}
else
{
lean_object* v_impl_2412_; lean_object* v___x_2413_; 
lean_dec(v_size_2273_);
v_impl_2412_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2270_, v_v_2271_, v_l_2276_);
v___x_2413_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2277_))
{
lean_object* v_size_2414_; lean_object* v_size_2415_; lean_object* v_k_2416_; lean_object* v_v_2417_; lean_object* v_l_2418_; lean_object* v_r_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; uint8_t v___x_2422_; 
v_size_2414_ = lean_ctor_get(v_r_2277_, 0);
v_size_2415_ = lean_ctor_get(v_impl_2412_, 0);
v_k_2416_ = lean_ctor_get(v_impl_2412_, 1);
v_v_2417_ = lean_ctor_get(v_impl_2412_, 2);
v_l_2418_ = lean_ctor_get(v_impl_2412_, 3);
v_r_2419_ = lean_ctor_get(v_impl_2412_, 4);
lean_inc(v_r_2419_);
v___x_2420_ = lean_unsigned_to_nat(3u);
v___x_2421_ = lean_nat_mul(v___x_2420_, v_size_2414_);
v___x_2422_ = lean_nat_dec_lt(v___x_2421_, v_size_2415_);
lean_dec(v___x_2421_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2426_; 
lean_dec(v_r_2419_);
v___x_2423_ = lean_nat_add(v___x_2413_, v_size_2415_);
v___x_2424_ = lean_nat_add(v___x_2423_, v_size_2414_);
lean_dec(v___x_2423_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 3, v_impl_2412_);
lean_ctor_set(v___x_2279_, 0, v___x_2424_);
v___x_2426_ = v___x_2279_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v___x_2424_);
lean_ctor_set(v_reuseFailAlloc_2427_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2427_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2427_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2427_, 4, v_r_2277_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
else
{
lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2484_; 
lean_inc(v_l_2418_);
lean_inc(v_v_2417_);
lean_inc(v_k_2416_);
lean_inc(v_size_2415_);
v_isSharedCheck_2484_ = !lean_is_exclusive(v_impl_2412_);
if (v_isSharedCheck_2484_ == 0)
{
lean_object* v_unused_2485_; lean_object* v_unused_2486_; lean_object* v_unused_2487_; lean_object* v_unused_2488_; lean_object* v_unused_2489_; 
v_unused_2485_ = lean_ctor_get(v_impl_2412_, 4);
lean_dec(v_unused_2485_);
v_unused_2486_ = lean_ctor_get(v_impl_2412_, 3);
lean_dec(v_unused_2486_);
v_unused_2487_ = lean_ctor_get(v_impl_2412_, 2);
lean_dec(v_unused_2487_);
v_unused_2488_ = lean_ctor_get(v_impl_2412_, 1);
lean_dec(v_unused_2488_);
v_unused_2489_ = lean_ctor_get(v_impl_2412_, 0);
lean_dec(v_unused_2489_);
v___x_2429_ = v_impl_2412_;
v_isShared_2430_ = v_isSharedCheck_2484_;
goto v_resetjp_2428_;
}
else
{
lean_dec(v_impl_2412_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2484_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v_size_2431_; lean_object* v_size_2432_; lean_object* v_k_2433_; lean_object* v_v_2434_; lean_object* v_l_2435_; lean_object* v_r_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; uint8_t v___x_2439_; 
v_size_2431_ = lean_ctor_get(v_l_2418_, 0);
v_size_2432_ = lean_ctor_get(v_r_2419_, 0);
v_k_2433_ = lean_ctor_get(v_r_2419_, 1);
v_v_2434_ = lean_ctor_get(v_r_2419_, 2);
v_l_2435_ = lean_ctor_get(v_r_2419_, 3);
v_r_2436_ = lean_ctor_get(v_r_2419_, 4);
v___x_2437_ = lean_unsigned_to_nat(2u);
v___x_2438_ = lean_nat_mul(v___x_2437_, v_size_2431_);
v___x_2439_ = lean_nat_dec_lt(v_size_2432_, v___x_2438_);
lean_dec(v___x_2438_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2441_; uint8_t v_isShared_2442_; uint8_t v_isSharedCheck_2468_; 
lean_inc(v_r_2436_);
lean_inc(v_l_2435_);
lean_inc(v_v_2434_);
lean_inc(v_k_2433_);
v_isSharedCheck_2468_ = !lean_is_exclusive(v_r_2419_);
if (v_isSharedCheck_2468_ == 0)
{
lean_object* v_unused_2469_; lean_object* v_unused_2470_; lean_object* v_unused_2471_; lean_object* v_unused_2472_; lean_object* v_unused_2473_; 
v_unused_2469_ = lean_ctor_get(v_r_2419_, 4);
lean_dec(v_unused_2469_);
v_unused_2470_ = lean_ctor_get(v_r_2419_, 3);
lean_dec(v_unused_2470_);
v_unused_2471_ = lean_ctor_get(v_r_2419_, 2);
lean_dec(v_unused_2471_);
v_unused_2472_ = lean_ctor_get(v_r_2419_, 1);
lean_dec(v_unused_2472_);
v_unused_2473_ = lean_ctor_get(v_r_2419_, 0);
lean_dec(v_unused_2473_);
v___x_2441_ = v_r_2419_;
v_isShared_2442_ = v_isSharedCheck_2468_;
goto v_resetjp_2440_;
}
else
{
lean_dec(v_r_2419_);
v___x_2441_ = lean_box(0);
v_isShared_2442_ = v_isSharedCheck_2468_;
goto v_resetjp_2440_;
}
v_resetjp_2440_:
{
lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2448_; lean_object* v___x_2456_; lean_object* v___y_2458_; 
v___x_2443_ = lean_nat_add(v___x_2413_, v_size_2415_);
lean_dec(v_size_2415_);
v___x_2444_ = lean_nat_add(v___x_2443_, v_size_2414_);
lean_dec(v___x_2443_);
v___x_2456_ = lean_nat_add(v___x_2413_, v_size_2431_);
if (!lean_is_scalar(v_l_2435_))
{
lean_object* v_size_2466_; 
v_size_2466_ = lean_ctor_get(v_l_2435_, 0);
lean_inc(v_size_2466_);
v___y_2458_ = v_size_2466_;
goto v___jp_2457_;
}
else
{
lean_object* v___x_2467_; 
v___x_2467_ = lean_unsigned_to_nat(0u);
v___y_2458_ = v___x_2467_;
goto v___jp_2457_;
}
v___jp_2445_:
{
lean_object* v___x_2449_; lean_object* v___x_2451_; 
v___x_2449_ = lean_nat_add(v___y_2447_, v___y_2448_);
lean_dec(v___y_2448_);
lean_dec(v___y_2447_);
if (v_isShared_2442_ == 0)
{
lean_ctor_set(v___x_2441_, 4, v_r_2277_);
lean_ctor_set(v___x_2441_, 3, v_r_2436_);
lean_ctor_set(v___x_2441_, 2, v_v_2275_);
lean_ctor_set(v___x_2441_, 1, v_k_2274_);
lean_ctor_set(v___x_2441_, 0, v___x_2449_);
v___x_2451_ = v___x_2441_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2455_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2455_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2455_, 3, v_r_2436_);
lean_ctor_set(v_reuseFailAlloc_2455_, 4, v_r_2277_);
v___x_2451_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2453_; 
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 4, v___x_2451_);
lean_ctor_set(v___x_2429_, 3, v___y_2446_);
lean_ctor_set(v___x_2429_, 2, v_v_2434_);
lean_ctor_set(v___x_2429_, 1, v_k_2433_);
lean_ctor_set(v___x_2429_, 0, v___x_2444_);
v___x_2453_ = v___x_2429_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_k_2433_);
lean_ctor_set(v_reuseFailAlloc_2454_, 2, v_v_2434_);
lean_ctor_set(v_reuseFailAlloc_2454_, 3, v___y_2446_);
lean_ctor_set(v_reuseFailAlloc_2454_, 4, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
v___jp_2457_:
{
lean_object* v___x_2459_; lean_object* v___x_2461_; 
v___x_2459_ = lean_nat_add(v___x_2456_, v___y_2458_);
lean_dec(v___y_2458_);
lean_dec(v___x_2456_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_l_2435_);
lean_ctor_set(v___x_2279_, 3, v_l_2418_);
lean_ctor_set(v___x_2279_, 2, v_v_2417_);
lean_ctor_set(v___x_2279_, 1, v_k_2416_);
lean_ctor_set(v___x_2279_, 0, v___x_2459_);
v___x_2461_ = v___x_2279_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v___x_2459_);
lean_ctor_set(v_reuseFailAlloc_2465_, 1, v_k_2416_);
lean_ctor_set(v_reuseFailAlloc_2465_, 2, v_v_2417_);
lean_ctor_set(v_reuseFailAlloc_2465_, 3, v_l_2418_);
lean_ctor_set(v_reuseFailAlloc_2465_, 4, v_l_2435_);
v___x_2461_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_nat_add(v___x_2413_, v_size_2414_);
if (!lean_is_scalar(v_r_2436_))
{
lean_object* v_size_2463_; 
v_size_2463_ = lean_ctor_get(v_r_2436_, 0);
lean_inc(v_size_2463_);
v___y_2446_ = v___x_2461_;
v___y_2447_ = v___x_2462_;
v___y_2448_ = v_size_2463_;
goto v___jp_2445_;
}
else
{
lean_object* v___x_2464_; 
v___x_2464_ = lean_unsigned_to_nat(0u);
v___y_2446_ = v___x_2461_;
v___y_2447_ = v___x_2462_;
v___y_2448_ = v___x_2464_;
goto v___jp_2445_;
}
}
}
}
}
else
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2479_; 
v___x_2474_ = lean_nat_add(v___x_2413_, v_size_2415_);
lean_dec(v_size_2415_);
v___x_2475_ = lean_nat_add(v___x_2474_, v_size_2414_);
lean_dec(v___x_2474_);
v___x_2476_ = lean_nat_add(v___x_2413_, v_size_2414_);
v___x_2477_ = lean_nat_add(v___x_2476_, v_size_2432_);
lean_dec(v___x_2476_);
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 4, v_r_2277_);
lean_ctor_set(v___x_2429_, 3, v_r_2419_);
lean_ctor_set(v___x_2429_, 2, v_v_2275_);
lean_ctor_set(v___x_2429_, 1, v_k_2274_);
lean_ctor_set(v___x_2429_, 0, v___x_2477_);
v___x_2479_ = v___x_2429_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v___x_2477_);
lean_ctor_set(v_reuseFailAlloc_2483_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2483_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2483_, 3, v_r_2419_);
lean_ctor_set(v_reuseFailAlloc_2483_, 4, v_r_2277_);
v___x_2479_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
lean_object* v___x_2481_; 
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v___x_2479_);
lean_ctor_set(v___x_2279_, 3, v_l_2418_);
lean_ctor_set(v___x_2279_, 2, v_v_2417_);
lean_ctor_set(v___x_2279_, 1, v_k_2416_);
lean_ctor_set(v___x_2279_, 0, v___x_2475_);
v___x_2481_ = v___x_2279_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2482_, 1, v_k_2416_);
lean_ctor_set(v_reuseFailAlloc_2482_, 2, v_v_2417_);
lean_ctor_set(v_reuseFailAlloc_2482_, 3, v_l_2418_);
lean_ctor_set(v_reuseFailAlloc_2482_, 4, v___x_2479_);
v___x_2481_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
return v___x_2481_;
}
}
}
}
}
}
else
{
lean_object* v_l_2490_; 
v_l_2490_ = lean_ctor_get(v_impl_2412_, 3);
if (!lean_is_scalar(v_l_2490_))
{
lean_object* v_r_2491_; lean_object* v_k_2492_; lean_object* v_v_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2504_; 
lean_inc_ref(v_l_2490_);
v_r_2491_ = lean_ctor_get(v_impl_2412_, 4);
v_k_2492_ = lean_ctor_get(v_impl_2412_, 1);
v_v_2493_ = lean_ctor_get(v_impl_2412_, 2);
v_isSharedCheck_2504_ = !lean_is_exclusive(v_impl_2412_);
if (v_isSharedCheck_2504_ == 0)
{
lean_object* v_unused_2505_; lean_object* v_unused_2506_; 
v_unused_2505_ = lean_ctor_get(v_impl_2412_, 3);
lean_dec(v_unused_2505_);
v_unused_2506_ = lean_ctor_get(v_impl_2412_, 0);
lean_dec(v_unused_2506_);
v___x_2495_ = v_impl_2412_;
v_isShared_2496_ = v_isSharedCheck_2504_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_r_2491_);
lean_inc(v_v_2493_);
lean_inc(v_k_2492_);
lean_dec(v_impl_2412_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2504_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2497_; lean_object* v___x_2499_; 
v___x_2497_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2491_);
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 3, v_r_2491_);
lean_ctor_set(v___x_2495_, 2, v_v_2275_);
lean_ctor_set(v___x_2495_, 1, v_k_2274_);
lean_ctor_set(v___x_2495_, 0, v___x_2413_);
v___x_2499_ = v___x_2495_;
goto v_reusejp_2498_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2503_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2503_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2503_, 3, v_r_2491_);
lean_ctor_set(v_reuseFailAlloc_2503_, 4, v_r_2491_);
v___x_2499_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2498_;
}
v_reusejp_2498_:
{
lean_object* v___x_2501_; 
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v___x_2499_);
lean_ctor_set(v___x_2279_, 3, v_l_2490_);
lean_ctor_set(v___x_2279_, 2, v_v_2493_);
lean_ctor_set(v___x_2279_, 1, v_k_2492_);
lean_ctor_set(v___x_2279_, 0, v___x_2497_);
v___x_2501_ = v___x_2279_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v___x_2497_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v_k_2492_);
lean_ctor_set(v_reuseFailAlloc_2502_, 2, v_v_2493_);
lean_ctor_set(v_reuseFailAlloc_2502_, 3, v_l_2490_);
lean_ctor_set(v_reuseFailAlloc_2502_, 4, v___x_2499_);
v___x_2501_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
return v___x_2501_;
}
}
}
}
else
{
lean_object* v_r_2507_; 
v_r_2507_ = lean_ctor_get(v_impl_2412_, 4);
lean_inc(v_r_2507_);
if (!lean_is_scalar(v_r_2507_))
{
lean_object* v_k_2508_; lean_object* v_v_2509_; lean_object* v___x_2511_; uint8_t v_isShared_2512_; uint8_t v_isSharedCheck_2532_; 
lean_inc(v_l_2490_);
v_k_2508_ = lean_ctor_get(v_impl_2412_, 1);
v_v_2509_ = lean_ctor_get(v_impl_2412_, 2);
v_isSharedCheck_2532_ = !lean_is_exclusive(v_impl_2412_);
if (v_isSharedCheck_2532_ == 0)
{
lean_object* v_unused_2533_; lean_object* v_unused_2534_; lean_object* v_unused_2535_; 
v_unused_2533_ = lean_ctor_get(v_impl_2412_, 4);
lean_dec(v_unused_2533_);
v_unused_2534_ = lean_ctor_get(v_impl_2412_, 3);
lean_dec(v_unused_2534_);
v_unused_2535_ = lean_ctor_get(v_impl_2412_, 0);
lean_dec(v_unused_2535_);
v___x_2511_ = v_impl_2412_;
v_isShared_2512_ = v_isSharedCheck_2532_;
goto v_resetjp_2510_;
}
else
{
lean_inc(v_v_2509_);
lean_inc(v_k_2508_);
lean_dec(v_impl_2412_);
v___x_2511_ = lean_box(0);
v_isShared_2512_ = v_isSharedCheck_2532_;
goto v_resetjp_2510_;
}
v_resetjp_2510_:
{
lean_object* v_k_2513_; lean_object* v_v_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2528_; 
v_k_2513_ = lean_ctor_get(v_r_2507_, 1);
v_v_2514_ = lean_ctor_get(v_r_2507_, 2);
v_isSharedCheck_2528_ = !lean_is_exclusive(v_r_2507_);
if (v_isSharedCheck_2528_ == 0)
{
lean_object* v_unused_2529_; lean_object* v_unused_2530_; lean_object* v_unused_2531_; 
v_unused_2529_ = lean_ctor_get(v_r_2507_, 4);
lean_dec(v_unused_2529_);
v_unused_2530_ = lean_ctor_get(v_r_2507_, 3);
lean_dec(v_unused_2530_);
v_unused_2531_ = lean_ctor_get(v_r_2507_, 0);
lean_dec(v_unused_2531_);
v___x_2516_ = v_r_2507_;
v_isShared_2517_ = v_isSharedCheck_2528_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_v_2514_);
lean_inc(v_k_2513_);
lean_dec(v_r_2507_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2528_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2518_; lean_object* v___x_2520_; 
v___x_2518_ = lean_unsigned_to_nat(3u);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_l_2490_);
lean_ctor_set(v___x_2516_, 3, v_l_2490_);
lean_ctor_set(v___x_2516_, 2, v_v_2509_);
lean_ctor_set(v___x_2516_, 1, v_k_2508_);
lean_ctor_set(v___x_2516_, 0, v___x_2413_);
v___x_2520_ = v___x_2516_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2527_; 
v_reuseFailAlloc_2527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2527_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2527_, 1, v_k_2508_);
lean_ctor_set(v_reuseFailAlloc_2527_, 2, v_v_2509_);
lean_ctor_set(v_reuseFailAlloc_2527_, 3, v_l_2490_);
lean_ctor_set(v_reuseFailAlloc_2527_, 4, v_l_2490_);
v___x_2520_ = v_reuseFailAlloc_2527_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
lean_object* v___x_2522_; 
if (v_isShared_2512_ == 0)
{
lean_ctor_set(v___x_2511_, 4, v_l_2490_);
lean_ctor_set(v___x_2511_, 2, v_v_2275_);
lean_ctor_set(v___x_2511_, 1, v_k_2274_);
lean_ctor_set(v___x_2511_, 0, v___x_2413_);
v___x_2522_ = v___x_2511_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_l_2490_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v_l_2490_);
v___x_2522_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
lean_object* v___x_2524_; 
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v___x_2522_);
lean_ctor_set(v___x_2279_, 3, v___x_2520_);
lean_ctor_set(v___x_2279_, 2, v_v_2514_);
lean_ctor_set(v___x_2279_, 1, v_k_2513_);
lean_ctor_set(v___x_2279_, 0, v___x_2518_);
v___x_2524_ = v___x_2279_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v___x_2518_);
lean_ctor_set(v_reuseFailAlloc_2525_, 1, v_k_2513_);
lean_ctor_set(v_reuseFailAlloc_2525_, 2, v_v_2514_);
lean_ctor_set(v_reuseFailAlloc_2525_, 3, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2525_, 4, v___x_2522_);
v___x_2524_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
return v___x_2524_;
}
}
}
}
}
}
else
{
lean_object* v___x_2536_; lean_object* v___x_2538_; 
v___x_2536_ = lean_unsigned_to_nat(2u);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 4, v_r_2507_);
lean_ctor_set(v___x_2279_, 3, v_impl_2412_);
lean_ctor_set(v___x_2279_, 0, v___x_2536_);
v___x_2538_ = v___x_2279_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v___x_2536_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_k_2274_);
lean_ctor_set(v_reuseFailAlloc_2539_, 2, v_v_2275_);
lean_ctor_set(v_reuseFailAlloc_2539_, 3, v_impl_2412_);
lean_ctor_set(v_reuseFailAlloc_2539_, 4, v_r_2507_);
v___x_2538_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
return v___x_2538_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2541_ = lean_unsigned_to_nat(1u);
v___x_2542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2541_);
lean_ctor_set(v___x_2542_, 1, v_k_2270_);
lean_ctor_set(v___x_2542_, 2, v_v_2271_);
lean_ctor_set(v___x_2542_, 3, v_t_2272_);
lean_ctor_set(v___x_2542_, 4, v_t_2272_);
return v___x_2542_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(lean_object* v_e_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_){
_start:
{
lean_object* v___y_2556_; uint8_t v___y_2557_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_2543_, v_a_2552_);
v___y_2556_ = _res.v0;
v___y_2557_ = _res.v1;
}
if (v___y_2557_ == 0)
{
if (lean_obj_tag(v___y_2556_) == 1)
{
lean_object* v_val_2558_; lean_object* v_a_2559_; lean_object* v_b_2560_; uint8_t v_isEq_2561_; uint8_t v_isNat_2562_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2566_; lean_object* v_fst_2578_; lean_object* v_snd_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; 
v_val_2558_ = lean_ctor_get(v___y_2556_, 0);
lean_inc(v_val_2558_);
lean_dec_ref_known(v___y_2556_, 1);
v_a_2559_ = lean_ctor_get(v_val_2558_, 0);
lean_inc_ref(v_a_2559_);
v_b_2560_ = lean_ctor_get(v_val_2558_, 1);
lean_inc_ref(v_b_2560_);
v_isEq_2561_ = lean_ctor_get_uint8(v_val_2558_, sizeof(void*)*2);
v_isNat_2562_ = lean_ctor_get_uint8(v_val_2558_, sizeof(void*)*2 + 1);
lean_dec(v_val_2558_);
if (v_isNat_2562_ == 0)
{
v_fst_2578_ = v_a_2559_;
v_snd_2579_ = v_b_2560_;
v___y_2580_ = v_a_2544_;
v___y_2581_ = v_a_2545_;
v___y_2582_ = v_a_2546_;
v___y_2583_ = v_a_2547_;
v___y_2584_ = v_a_2548_;
v___y_2585_ = v_a_2549_;
v___y_2586_ = v_a_2550_;
v___y_2587_ = v_a_2551_;
v___y_2588_ = v_a_2552_;
v___y_2589_ = v_a_2553_;
v___y_2590_ = v_a_2554_;
goto v___jp_2577_;
}
else
{
lean_object* v___y_2610_; uint8_t v___y_2611_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_a_2559_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_);
v___y_2610_ = _res.v0;
v___y_2611_ = _res.v1;
}
if (v___y_2611_ == 0)
{
lean_object* v___y_2612_; uint8_t v___y_2613_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_2610_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_);
v___y_2612_ = _res.v0;
v___y_2613_ = _res.v1;
}
if (v___y_2613_ == 0)
{
lean_object* v___y_2614_; uint8_t v___y_2615_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_b_2560_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_);
v___y_2614_ = _res.v0;
v___y_2615_ = _res.v1;
}
if (v___y_2615_ == 0)
{
lean_object* v___y_2616_; uint8_t v___y_2617_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_2614_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_);
v___y_2616_ = _res.v0;
v___y_2617_ = _res.v1;
}
if (v___y_2617_ == 0)
{
v_fst_2578_ = v___y_2612_;
v_snd_2579_ = v___y_2616_;
v___y_2580_ = v_a_2544_;
v___y_2581_ = v_a_2545_;
v___y_2582_ = v_a_2546_;
v___y_2583_ = v_a_2547_;
v___y_2584_ = v_a_2548_;
v___y_2585_ = v_a_2549_;
v___y_2586_ = v_a_2550_;
v___y_2587_ = v_a_2551_;
v___y_2588_ = v_a_2552_;
v___y_2589_ = v_a_2553_;
v___y_2590_ = v_a_2554_;
goto v___jp_2577_;
}
else
{
uint8_t v_tag_2618_; 
lean_dec(v___y_2612_);
v_tag_2618_ = 1;
struct lean_results_1 _res = {v___y_2616_, v_tag_2618_};
return _res;
}
}
else
{
uint8_t v_tag_2619_; 
lean_dec(v___y_2612_);
v_tag_2619_ = 1;
struct lean_results_1 _res = {v___y_2614_, v_tag_2619_};
return _res;
}
}
else
{
uint8_t v_tag_2620_; 
lean_dec_ref(v_b_2560_);
v_tag_2620_ = 1;
struct lean_results_1 _res = {v___y_2612_, v_tag_2620_};
return _res;
}
}
else
{
uint8_t v_tag_2621_; 
lean_dec_ref(v_b_2560_);
v_tag_2621_ = 1;
struct lean_results_1 _res = {v___y_2610_, v_tag_2621_};
return _res;
}
}
v___jp_2563_:
{
if (v_isEq_2561_ == 0)
{
uint8_t v_tag_2567_; 
lean_dec_ref(v___y_2565_);
v_tag_2567_ = 0;
struct lean_results_1 _res = {v___y_2566_, v_tag_2567_};
return _res;
}
else
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___y_2570_; uint8_t v___y_2571_; uint8_t v___x_2572_; 
v___x_2568_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
v___x_2569_ = l_Int_Internal_Linear_Poly_mul(v___y_2565_, v___x_2568_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2569_, v___y_2564_);
v___y_2570_ = _res.v0;
v___y_2571_ = _res.v1;
}
v___x_2572_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v___y_2570_, v___y_2566_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; uint8_t v_tag_2575_; 
v___x_2573_ = lean_box(0);
v___x_2574_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v___y_2570_, v___x_2573_, v___y_2566_);
v_tag_2575_ = 0;
struct lean_results_1 _res = {v___x_2574_, v_tag_2575_};
return _res;
}
else
{
uint8_t v_tag_2576_; 
lean_dec(v___y_2570_);
v_tag_2576_ = 0;
struct lean_results_1 _res = {v___y_2566_, v_tag_2576_};
return _res;
}
}
}
v___jp_2577_:
{
lean_object* v___y_2591_; uint8_t v___y_2592_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_fst_2578_, v___y_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
lean_object* v___y_2593_; uint8_t v___y_2594_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_snd_2579_, v___y_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_);
v___y_2593_ = _res.v0;
v___y_2594_ = _res.v1;
}
if (v___y_2594_ == 0)
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2595_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2595_, 0, v___y_2591_);
lean_ctor_set(v___x_2595_, 1, v___y_2593_);
v___x_2596_ = l_Int_Internal_Linear_Expr_norm(v___x_2595_);
lean_dec_ref_known(v___x_2595_, 2);
v___x_2597_ = l_Int_Internal_Linear_Poly_getConst(v___x_2596_);
v___x_2598_ = lean_int_neg(v___x_2597_);
lean_dec(v___x_2597_);
v___x_2599_ = l_Int_Internal_Linear_Poly_addConst(v___x_2596_, v___x_2598_);
lean_dec(v___x_2598_);
if (lean_ptr_tag(v___x_2599_) == 0)
{
lean_object* v___x_2600_; uint8_t v_tag_2601_; 
lean_dec_ref_known(v___x_2599_, 1);
v___x_2600_ = lean_box(1);
v_tag_2601_ = 0;
struct lean_results_1 _res = {v___x_2600_, v_tag_2601_};
return _res;
}
else
{
lean_object* v___y_2602_; uint8_t v___y_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; 
lean_inc_ref(v___x_2599_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2599_, v___y_2580_);
v___y_2602_ = _res.v0;
v___y_2603_ = _res.v1;
}
v___x_2604_ = lean_box(1);
v___x_2605_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v___y_2602_, v___x_2604_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2606_ = lean_box(0);
v___x_2607_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v___y_2602_, v___x_2606_, v___x_2604_);
v___y_2564_ = v___y_2580_;
v___y_2565_ = v___x_2599_;
v___y_2566_ = v___x_2607_;
goto v___jp_2563_;
}
else
{
lean_dec(v___y_2602_);
v___y_2564_ = v___y_2580_;
v___y_2565_ = v___x_2599_;
v___y_2566_ = v___x_2604_;
goto v___jp_2563_;
}
}
}
else
{
uint8_t v_tag_2608_; 
lean_dec(v___y_2591_);
v_tag_2608_ = 1;
struct lean_results_1 _res = {v___y_2593_, v_tag_2608_};
return _res;
}
}
else
{
uint8_t v_tag_2609_; 
lean_dec_ref(v_snd_2579_);
v_tag_2609_ = 1;
struct lean_results_1 _res = {v___y_2591_, v_tag_2609_};
return _res;
}
}
}
else
{
lean_object* v___x_2622_; uint8_t v_tag_2623_; 
lean_dec(v___y_2556_);
v___x_2622_ = lean_box(1);
v_tag_2623_ = 0;
struct lean_results_1 _res = {v___x_2622_, v_tag_2623_};
return _res;
}
}
else
{
uint8_t v_tag_2624_; 
v_tag_2624_ = 1;
struct lean_results_1 _res = {v___y_2556_, v_tag_2624_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed(lean_object* v_e_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(v_e_2625_, v_a_2626_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
v_res_2638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2638_, 0, _res.v0);
}
lean_dec(v_a_2636_);
lean_dec_ref(v_a_2635_);
lean_dec(v_a_2634_);
lean_dec_ref(v_a_2633_);
lean_dec(v_a_2632_);
lean_dec_ref(v_a_2631_);
lean_dec(v_a_2630_);
lean_dec_ref(v_a_2629_);
lean_dec(v_a_2628_);
lean_dec(v_a_2627_);
lean_dec(v_a_2626_);
return v_res_2638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(lean_object* v_e_2639_, lean_object* v_generation_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2639_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_, v___y_2651_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___boxed(lean_object* v_e_2655_, lean_object* v_generation_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
lean_object* v_res_2669_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(v_e_2655_, v_generation_2656_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v_res_2669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2669_, 0, _res.v0);
}
lean_dec(v___y_2667_);
lean_dec_ref(v___y_2666_);
lean_dec(v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec(v___y_2663_);
lean_dec_ref(v___y_2662_);
lean_dec(v___y_2661_);
lean_dec_ref(v___y_2660_);
lean_dec(v___y_2659_);
lean_dec(v___y_2658_);
lean_dec(v___y_2657_);
lean_dec(v_generation_2656_);
return v_res_2669_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(lean_object* v_00_u03b2_2670_, lean_object* v_k_2671_, lean_object* v_t_2672_){
_start:
{
uint8_t v___x_2673_; 
v___x_2673_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2671_, v_t_2672_);
return v___x_2673_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___boxed(lean_object* v_00_u03b2_2674_, lean_object* v_k_2675_, lean_object* v_t_2676_){
_start:
{
uint8_t v_res_2677_; lean_object* v_r_2678_; 
v_res_2677_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(v_00_u03b2_2674_, v_k_2675_, v_t_2676_);
lean_dec(v_t_2676_);
lean_dec(v_k_2675_);
v_r_2678_ = lean_box(v_res_2677_);
return v_r_2678_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2(lean_object* v_00_u03b2_2679_, lean_object* v_k_2680_, lean_object* v_v_2681_, lean_object* v_t_2682_, lean_object* v_hl_2683_){
_start:
{
lean_object* v___x_2684_; 
v___x_2684_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2680_, v_v_2681_, v_t_2682_);
return v___x_2684_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(lean_object* v_x_2685_, lean_object* v_y_2686_){
_start:
{
uint8_t v___x_2687_; 
v___x_2687_ = lean_nat_dec_lt(v_x_2685_, v_y_2686_);
if (v___x_2687_ == 0)
{
uint8_t v___x_2688_; 
v___x_2688_ = lean_nat_dec_eq(v_x_2685_, v_y_2686_);
if (v___x_2688_ == 0)
{
uint8_t v___x_2689_; 
v___x_2689_ = 2;
return v___x_2689_;
}
else
{
uint8_t v___x_2690_; 
v___x_2690_ = 1;
return v___x_2690_;
}
}
else
{
uint8_t v___x_2691_; 
v___x_2691_ = 0;
return v___x_2691_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed(lean_object* v_x_2692_, lean_object* v_y_2693_){
_start:
{
uint8_t v_res_2694_; lean_object* v_r_2695_; 
v_res_2694_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(v_x_2692_, v_y_2693_);
lean_dec(v_y_2693_);
lean_dec(v_x_2692_);
v_r_2695_ = lean_box(v_res_2694_);
return v_r_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1(lean_object* v___f_2696_, lean_object* v_x1_2697_, lean_object* v_x2_2698_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___f_2696_, v_x1_2697_, v_x2_2698_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3(lean_object* v___f_2700_, lean_object* v_x1_2701_, lean_object* v_x2_2702_){
_start:
{
lean_object* v___x_2703_; 
v___x_2703_ = l_Std_DTreeMap_Internal_Impl_inter___at___00Std_DTreeMap_inter_spec__0___redArg(v___f_2700_, v_x1_2701_, v_x2_2702_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2(lean_object* v_supported_2706_, lean_object* v_sub_2707_){
_start:
{
lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2708_ = lean_apply_1(v_supported_2706_, v_sub_2707_);
v___x_2709_ = lean_unbox(v___x_2708_);
if (v___x_2709_ == 0)
{
lean_object* v___x_2710_; 
v___x_2710_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0));
return v___x_2710_;
}
else
{
lean_object* v___x_2711_; 
v___x_2711_ = lean_box(0);
return v___x_2711_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(lean_object* v_x_2712_){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = lean_box(0);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed(lean_object* v_x_2714_){
_start:
{
lean_object* v_res_2715_; 
v_res_2715_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(v_x_2714_);
lean_dec_ref(v_x_2714_);
return v_res_2715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_a_2716_, lean_object* v_x_2717_){
_start:
{
if (!lean_is_scalar(v_x_2717_))
{
lean_object* v_key_2719_; lean_object* v_value_2720_; lean_object* v_tail_2721_; uint8_t v___x_2722_; 
v_key_2719_ = lean_ctor_get(v_x_2717_, 0);
v_value_2720_ = lean_ctor_get(v_x_2717_, 1);
v_tail_2721_ = lean_ctor_get(v_x_2717_, 2);
v___x_2722_ = l_Lean_ExprStructEq_beq(v_key_2719_, v_a_2716_);
if (v___x_2722_ == 0)
{
v_x_2717_ = v_tail_2721_;
goto _start;
}
else
{
lean_object* v___x_2724_; 
lean_inc(v_value_2720_);
v___x_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2724_, 0, v_value_2720_);
return v___x_2724_;
}
}
else
{
lean_object* v___x_2718_; 
v___x_2718_ = lean_box(0);
return v___x_2718_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_a_2725_, lean_object* v_x_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_2725_, v_x_2726_);
lean_dec(v_x_2726_);
lean_dec_ref(v_a_2725_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(lean_object* v_m_2728_, lean_object* v_a_2729_){
_start:
{
lean_object* v_buckets_2730_; lean_object* v___x_2731_; uint64_t v___x_2732_; uint64_t v___x_2733_; uint64_t v___x_2734_; uint64_t v_fold_2735_; uint64_t v___x_2736_; uint64_t v___x_2737_; uint64_t v___x_2738_; size_t v___x_2739_; size_t v___x_2740_; size_t v___x_2741_; size_t v___x_2742_; size_t v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; 
v_buckets_2730_ = lean_ctor_get(v_m_2728_, 1);
v___x_2731_ = lean_array_get_size(v_buckets_2730_);
v___x_2732_ = l_Lean_ExprStructEq_hash(v_a_2729_);
v___x_2733_ = 32ULL;
v___x_2734_ = lean_uint64_shift_right(v___x_2732_, v___x_2733_);
v_fold_2735_ = lean_uint64_xor(v___x_2732_, v___x_2734_);
v___x_2736_ = 16ULL;
v___x_2737_ = lean_uint64_shift_right(v_fold_2735_, v___x_2736_);
v___x_2738_ = lean_uint64_xor(v_fold_2735_, v___x_2737_);
v___x_2739_ = lean_uint64_to_usize(v___x_2738_);
v___x_2740_ = lean_usize_of_nat(v___x_2731_);
v___x_2741_ = ((size_t)1ULL);
v___x_2742_ = lean_usize_sub(v___x_2740_, v___x_2741_);
v___x_2743_ = lean_usize_land(v___x_2739_, v___x_2742_);
v___x_2744_ = lean_array_uget_borrowed(v_buckets_2730_, v___x_2743_);
v___x_2745_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_2729_, v___x_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_2746_, lean_object* v_a_2747_){
_start:
{
lean_object* v_res_2748_; 
v_res_2748_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_2746_, v_a_2747_);
lean_dec_ref(v_a_2747_);
lean_dec_ref(v_m_2746_);
return v_res_2748_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_2749_, lean_object* v_x_2750_){
_start:
{
if (!lean_is_scalar(v_x_2750_))
{
lean_object* v_key_2752_; lean_object* v_tail_2753_; uint8_t v___x_2754_; 
v_key_2752_ = lean_ctor_get(v_x_2750_, 0);
v_tail_2753_ = lean_ctor_get(v_x_2750_, 2);
v___x_2754_ = l_Lean_ExprStructEq_beq(v_key_2752_, v_a_2749_);
if (v___x_2754_ == 0)
{
v_x_2750_ = v_tail_2753_;
goto _start;
}
else
{
return v___x_2754_;
}
}
else
{
uint8_t v___x_2751_; 
v___x_2751_ = 0;
return v___x_2751_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_2756_, lean_object* v_x_2757_){
_start:
{
uint8_t v_res_2758_; lean_object* v_r_2759_; 
v_res_2758_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_2756_, v_x_2757_);
lean_dec(v_x_2757_);
lean_dec_ref(v_a_2756_);
v_r_2759_ = lean_box(v_res_2758_);
return v_r_2759_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_2760_, lean_object* v_x_2761_){
_start:
{
if (!lean_is_scalar(v_x_2761_))
{
lean_object* v_key_2762_; lean_object* v_value_2763_; lean_object* v_tail_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2787_; 
v_key_2762_ = lean_ctor_get(v_x_2761_, 0);
v_value_2763_ = lean_ctor_get(v_x_2761_, 1);
v_tail_2764_ = lean_ctor_get(v_x_2761_, 2);
v_isSharedCheck_2787_ = !lean_is_exclusive(v_x_2761_);
if (v_isSharedCheck_2787_ == 0)
{
v___x_2766_ = v_x_2761_;
v_isShared_2767_ = v_isSharedCheck_2787_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_tail_2764_);
lean_inc(v_value_2763_);
lean_inc(v_key_2762_);
lean_dec(v_x_2761_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2787_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2768_; uint64_t v___x_2769_; uint64_t v___x_2770_; uint64_t v___x_2771_; uint64_t v_fold_2772_; uint64_t v___x_2773_; uint64_t v___x_2774_; uint64_t v___x_2775_; size_t v___x_2776_; size_t v___x_2777_; size_t v___x_2778_; size_t v___x_2779_; size_t v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2783_; 
v___x_2768_ = lean_array_get_size(v_x_2760_);
v___x_2769_ = l_Lean_ExprStructEq_hash(v_key_2762_);
v___x_2770_ = 32ULL;
v___x_2771_ = lean_uint64_shift_right(v___x_2769_, v___x_2770_);
v_fold_2772_ = lean_uint64_xor(v___x_2769_, v___x_2771_);
v___x_2773_ = 16ULL;
v___x_2774_ = lean_uint64_shift_right(v_fold_2772_, v___x_2773_);
v___x_2775_ = lean_uint64_xor(v_fold_2772_, v___x_2774_);
v___x_2776_ = lean_uint64_to_usize(v___x_2775_);
v___x_2777_ = lean_usize_of_nat(v___x_2768_);
v___x_2778_ = ((size_t)1ULL);
v___x_2779_ = lean_usize_sub(v___x_2777_, v___x_2778_);
v___x_2780_ = lean_usize_land(v___x_2776_, v___x_2779_);
v___x_2781_ = lean_array_uget_borrowed(v_x_2760_, v___x_2780_);
lean_inc(v___x_2781_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 2, v___x_2781_);
v___x_2783_ = v___x_2766_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v_key_2762_);
lean_ctor_set(v_reuseFailAlloc_2786_, 1, v_value_2763_);
lean_ctor_set(v_reuseFailAlloc_2786_, 2, v___x_2781_);
v___x_2783_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
lean_object* v___x_2784_; 
v___x_2784_ = lean_array_uset(v_x_2760_, v___x_2780_, v___x_2783_);
v_x_2760_ = v___x_2784_;
v_x_2761_ = v_tail_2764_;
goto _start;
}
}
}
else
{
return v_x_2760_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object* v_i_2788_, lean_object* v_source_2789_, lean_object* v_target_2790_){
_start:
{
lean_object* v___x_2791_; uint8_t v___x_2792_; 
v___x_2791_ = lean_array_get_size(v_source_2789_);
v___x_2792_ = lean_nat_dec_lt(v_i_2788_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_dec_ref(v_source_2789_);
lean_dec(v_i_2788_);
return v_target_2790_;
}
else
{
lean_object* v_xs_2793_; lean_object* v_es_2794_; lean_object* v___x_2795_; lean_object* v_source_2796_; lean_object* v_target_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v_xs_2793_ = lean_ensure_exclusive_array(v_source_2789_);
v_es_2794_ = lean_array_fget_borrowed(v_xs_2793_, v_i_2788_);
v___x_2795_ = lean_box(0);
v_source_2796_ = lean_array_fset_exclusive_no_dec(v_xs_2793_, v_i_2788_, v___x_2795_);
v_target_2797_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_target_2790_, v_es_2794_);
v___x_2798_ = lean_unsigned_to_nat(1u);
v___x_2799_ = lean_nat_add(v_i_2788_, v___x_2798_);
lean_dec(v_i_2788_);
v_i_2788_ = v___x_2799_;
v_source_2789_ = v_source_2796_;
v_target_2790_ = v_target_2797_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_data_2801_){
_start:
{
lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v_nbuckets_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2802_ = lean_array_get_size(v_data_2801_);
v___x_2803_ = lean_unsigned_to_nat(2u);
v_nbuckets_2804_ = lean_nat_mul(v___x_2802_, v___x_2803_);
v___x_2805_ = lean_unsigned_to_nat(0u);
v___x_2806_ = lean_box(0);
v___x_2807_ = lean_mk_array(v_nbuckets_2804_, v___x_2806_);
v___x_2808_ = lean_array_propagate_mark(v_data_2801_, v___x_2807_);
v___x_2809_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v___x_2805_, v_data_2801_, v___x_2808_);
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_a_2810_, lean_object* v_b_2811_, lean_object* v_x_2812_){
_start:
{
if (!lean_is_scalar(v_x_2812_))
{
lean_object* v_key_2813_; lean_object* v_value_2814_; lean_object* v_tail_2815_; lean_object* v___x_2817_; uint8_t v_isShared_2818_; uint8_t v_isSharedCheck_2827_; 
v_key_2813_ = lean_ctor_get(v_x_2812_, 0);
v_value_2814_ = lean_ctor_get(v_x_2812_, 1);
v_tail_2815_ = lean_ctor_get(v_x_2812_, 2);
v_isSharedCheck_2827_ = !lean_is_exclusive(v_x_2812_);
if (v_isSharedCheck_2827_ == 0)
{
v___x_2817_ = v_x_2812_;
v_isShared_2818_ = v_isSharedCheck_2827_;
goto v_resetjp_2816_;
}
else
{
lean_inc(v_tail_2815_);
lean_inc(v_value_2814_);
lean_inc(v_key_2813_);
lean_dec(v_x_2812_);
v___x_2817_ = lean_box(0);
v_isShared_2818_ = v_isSharedCheck_2827_;
goto v_resetjp_2816_;
}
v_resetjp_2816_:
{
uint8_t v___x_2819_; 
v___x_2819_ = l_Lean_ExprStructEq_beq(v_key_2813_, v_a_2810_);
if (v___x_2819_ == 0)
{
lean_object* v___x_2820_; lean_object* v___x_2822_; 
v___x_2820_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_2810_, v_b_2811_, v_tail_2815_);
if (v_isShared_2818_ == 0)
{
lean_ctor_set(v___x_2817_, 2, v___x_2820_);
v___x_2822_ = v___x_2817_;
goto v_reusejp_2821_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v_key_2813_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_value_2814_);
lean_ctor_set(v_reuseFailAlloc_2823_, 2, v___x_2820_);
v___x_2822_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2821_;
}
v_reusejp_2821_:
{
return v___x_2822_;
}
}
else
{
lean_object* v___x_2825_; 
lean_dec(v_value_2814_);
lean_dec(v_key_2813_);
if (v_isShared_2818_ == 0)
{
lean_ctor_set(v___x_2817_, 1, v_b_2811_);
lean_ctor_set(v___x_2817_, 0, v_a_2810_);
v___x_2825_ = v___x_2817_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2826_; 
v_reuseFailAlloc_2826_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2826_, 0, v_a_2810_);
lean_ctor_set(v_reuseFailAlloc_2826_, 1, v_b_2811_);
lean_ctor_set(v_reuseFailAlloc_2826_, 2, v_tail_2815_);
v___x_2825_ = v_reuseFailAlloc_2826_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
return v___x_2825_;
}
}
}
}
else
{
lean_dec(v_b_2811_);
lean_dec_ref(v_a_2810_);
return v_x_2812_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(lean_object* v_m_2828_, lean_object* v_a_2829_, lean_object* v_b_2830_){
_start:
{
lean_object* v_size_2831_; lean_object* v_buckets_2832_; lean_object* v___x_2834_; uint8_t v_isShared_2835_; uint8_t v_isSharedCheck_2875_; 
v_size_2831_ = lean_ctor_get(v_m_2828_, 0);
v_buckets_2832_ = lean_ctor_get(v_m_2828_, 1);
v_isSharedCheck_2875_ = !lean_is_exclusive(v_m_2828_);
if (v_isSharedCheck_2875_ == 0)
{
v___x_2834_ = v_m_2828_;
v_isShared_2835_ = v_isSharedCheck_2875_;
goto v_resetjp_2833_;
}
else
{
lean_inc(v_buckets_2832_);
lean_inc(v_size_2831_);
lean_dec(v_m_2828_);
v___x_2834_ = lean_box(0);
v_isShared_2835_ = v_isSharedCheck_2875_;
goto v_resetjp_2833_;
}
v_resetjp_2833_:
{
lean_object* v___x_2836_; uint64_t v___x_2837_; uint64_t v___x_2838_; uint64_t v___x_2839_; uint64_t v_fold_2840_; uint64_t v___x_2841_; uint64_t v___x_2842_; uint64_t v___x_2843_; size_t v___x_2844_; size_t v___x_2845_; size_t v___x_2846_; size_t v___x_2847_; size_t v___x_2848_; lean_object* v_bkt_2849_; uint8_t v___x_2850_; 
v___x_2836_ = lean_array_get_size(v_buckets_2832_);
v___x_2837_ = l_Lean_ExprStructEq_hash(v_a_2829_);
v___x_2838_ = 32ULL;
v___x_2839_ = lean_uint64_shift_right(v___x_2837_, v___x_2838_);
v_fold_2840_ = lean_uint64_xor(v___x_2837_, v___x_2839_);
v___x_2841_ = 16ULL;
v___x_2842_ = lean_uint64_shift_right(v_fold_2840_, v___x_2841_);
v___x_2843_ = lean_uint64_xor(v_fold_2840_, v___x_2842_);
v___x_2844_ = lean_uint64_to_usize(v___x_2843_);
v___x_2845_ = lean_usize_of_nat(v___x_2836_);
v___x_2846_ = ((size_t)1ULL);
v___x_2847_ = lean_usize_sub(v___x_2845_, v___x_2846_);
v___x_2848_ = lean_usize_land(v___x_2844_, v___x_2847_);
v_bkt_2849_ = lean_array_uget_borrowed(v_buckets_2832_, v___x_2848_);
v___x_2850_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_2829_, v_bkt_2849_);
if (v___x_2850_ == 0)
{
lean_object* v___x_2851_; lean_object* v_size_x27_2852_; lean_object* v___x_2853_; lean_object* v_buckets_x27_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; uint8_t v___x_2860_; 
v___x_2851_ = lean_unsigned_to_nat(1u);
v_size_x27_2852_ = lean_nat_add(v_size_2831_, v___x_2851_);
lean_dec(v_size_2831_);
lean_inc(v_bkt_2849_);
v___x_2853_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2853_, 0, v_a_2829_);
lean_ctor_set(v___x_2853_, 1, v_b_2830_);
lean_ctor_set(v___x_2853_, 2, v_bkt_2849_);
v_buckets_x27_2854_ = lean_array_uset(v_buckets_2832_, v___x_2848_, v___x_2853_);
v___x_2855_ = lean_unsigned_to_nat(4u);
v___x_2856_ = lean_nat_mul(v_size_x27_2852_, v___x_2855_);
v___x_2857_ = lean_unsigned_to_nat(3u);
v___x_2858_ = lean_nat_div(v___x_2856_, v___x_2857_);
lean_dec(v___x_2856_);
v___x_2859_ = lean_array_get_size(v_buckets_x27_2854_);
v___x_2860_ = lean_nat_dec_le(v___x_2858_, v___x_2859_);
lean_dec(v___x_2858_);
if (v___x_2860_ == 0)
{
lean_object* v_val_2861_; lean_object* v___x_2863_; 
v_val_2861_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_buckets_x27_2854_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 1, v_val_2861_);
lean_ctor_set(v___x_2834_, 0, v_size_x27_2852_);
v___x_2863_ = v___x_2834_;
goto v_reusejp_2862_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v_size_x27_2852_);
lean_ctor_set(v_reuseFailAlloc_2864_, 1, v_val_2861_);
v___x_2863_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2862_;
}
v_reusejp_2862_:
{
return v___x_2863_;
}
}
else
{
lean_object* v___x_2866_; 
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 1, v_buckets_x27_2854_);
lean_ctor_set(v___x_2834_, 0, v_size_x27_2852_);
v___x_2866_ = v___x_2834_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2867_; 
v_reuseFailAlloc_2867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2867_, 0, v_size_x27_2852_);
lean_ctor_set(v_reuseFailAlloc_2867_, 1, v_buckets_x27_2854_);
v___x_2866_ = v_reuseFailAlloc_2867_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
return v___x_2866_;
}
}
}
else
{
lean_object* v___x_2868_; lean_object* v_buckets_x27_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
lean_inc(v_bkt_2849_);
v___x_2868_ = lean_box(0);
v_buckets_x27_2869_ = lean_array_uset(v_buckets_2832_, v___x_2848_, v___x_2868_);
v___x_2870_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_2829_, v_b_2830_, v_bkt_2849_);
v___x_2871_ = lean_array_uset(v_buckets_x27_2869_, v___x_2848_, v___x_2870_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 1, v___x_2871_);
v___x_2873_ = v___x_2834_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v_size_2831_);
lean_ctor_set(v_reuseFailAlloc_2874_, 1, v___x_2871_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(lean_object* v_atom_2882_, lean_object* v_and_2883_, lean_object* v_or_2884_, lean_object* v_skip_x3f_2885_, lean_object* v_skipConjunct_x3f_2886_, lean_object* v_finishOr_x3f_2887_, lean_object* v_e_2888_, lean_object* v_a_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v_a_2903_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2908_ = lean_st_ref_get(v_a_2889_);
v___x_2909_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_2908_, v_e_2888_);
lean_dec(v___x_2908_);
if (!lean_is_scalar(v___x_2909_))
{
lean_object* v_val_2945_; uint8_t v_tag_2946_; 
lean_dec_ref(v_e_2888_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_dec_ref(v_atom_2882_);
v_val_2945_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_val_2945_);
lean_dec_ref_known(v___x_2909_, 1);
v_tag_2946_ = 0;
struct lean_results_1 _res = {v_val_2945_, v_tag_2946_};
return _res;
}
else
{
lean_object* v___x_2910_; 
lean_inc_ref(v_skip_x3f_2885_);
lean_inc_ref(v_e_2888_);
v___x_2910_ = lean_apply_1(v_skip_x3f_2885_, v_e_2888_);
if (lean_obj_tag(v___x_2910_) == 1)
{
lean_object* v_val_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; uint8_t v_tag_2915_; 
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_dec_ref(v_atom_2882_);
v_val_2911_ = lean_ctor_get(v___x_2910_, 0);
lean_inc_n(v_val_2911_, 2);
lean_dec_ref_known(v___x_2910_, 1);
v___x_2912_ = lean_st_ref_take(v_a_2889_);
v___x_2913_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_2912_, v_e_2888_, v_val_2911_);
v___x_2914_ = lean_st_ref_put(v_a_2889_, v___x_2913_);
v_tag_2915_ = 0;
struct lean_results_1 _res = {v_val_2911_, v_tag_2915_};
return _res;
}
else
{
lean_object* v___x_2916_; uint8_t v___x_2917_; 
lean_dec(v___x_2910_);
v___x_2916_ = l_Lean_Expr_cleanupAnnotations(v_e_2888_);
v___x_2917_ = l_Lean_Expr_isApp(v___x_2916_);
if (v___x_2917_ == 0)
{
lean_object* v___x_2918_; 
lean_dec_ref(v___x_2916_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_inc(v___y_2900_);
lean_inc_ref(v___y_2899_);
lean_inc(v___y_2898_);
lean_inc_ref(v___y_2897_);
lean_inc(v___y_2896_);
lean_inc_ref(v___y_2895_);
lean_inc(v___y_2894_);
lean_inc_ref(v___y_2893_);
lean_inc(v___y_2892_);
lean_inc(v___y_2891_);
lean_inc(v___y_2890_);
lean_inc_ref(v_e_2888_);
v___x_2918_ = lean_apply_13(v_atom_2882_, v_e_2888_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_, lean_box(0));
if (lean_ptr_tag(v___x_2918_) == 0)
{
lean_object* v_a_2919_; 
v_a_2919_ = lean_ctor_get(v___x_2918_, 0);
lean_inc(v_a_2919_);
lean_dec_ref_known(v___x_2918_, 1);
v_a_2903_ = v_a_2919_;
goto v___jp_2902_;
}
else
{
lean_dec_ref(v_e_2888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2918_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2918_);
lean_dec_ref(v___x_2918_);
return _res;
}
}
else
{
lean_object* v___x_2920_; uint8_t v___x_2921_; 
v___x_2920_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2916_);
v___x_2921_ = l_Lean_Expr_isApp(v___x_2920_);
if (v___x_2921_ == 0)
{
lean_object* v___x_2922_; 
lean_dec_ref(v___x_2920_);
lean_dec_ref(v___x_2916_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_inc(v___y_2900_);
lean_inc_ref(v___y_2899_);
lean_inc(v___y_2898_);
lean_inc_ref(v___y_2897_);
lean_inc(v___y_2896_);
lean_inc_ref(v___y_2895_);
lean_inc(v___y_2894_);
lean_inc_ref(v___y_2893_);
lean_inc(v___y_2892_);
lean_inc(v___y_2891_);
lean_inc(v___y_2890_);
lean_inc_ref(v_e_2888_);
v___x_2922_ = lean_apply_13(v_atom_2882_, v_e_2888_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_, lean_box(0));
if (lean_ptr_tag(v___x_2922_) == 0)
{
lean_object* v_a_2923_; 
v_a_2923_ = lean_ctor_get(v___x_2922_, 0);
lean_inc(v_a_2923_);
lean_dec_ref_known(v___x_2922_, 1);
v_a_2903_ = v_a_2923_;
goto v___jp_2902_;
}
else
{
lean_dec_ref(v_e_2888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2922_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2922_);
lean_dec_ref(v___x_2922_);
return _res;
}
}
else
{
lean_object* v_arg_2924_; lean_object* v_arg_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; uint8_t v___x_2928_; 
v_arg_2924_ = lean_ctor_get(v___x_2916_, 1);
lean_inc_ref(v_arg_2924_);
lean_dec_ref(v___x_2916_);
v_arg_2925_ = lean_ctor_get(v___x_2920_, 1);
lean_inc_ref(v_arg_2925_);
v___x_2926_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2920_);
lean_dec_ref(v___x_2920_);
v___x_2927_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_2928_ = l_Lean_Expr_isConstOf(v___x_2926_, v___x_2927_);
if (v___x_2928_ == 0)
{
lean_object* v___x_2929_; uint8_t v___x_2930_; 
v___x_2929_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_2930_ = l_Lean_Expr_isConstOf(v___x_2926_, v___x_2929_);
lean_dec_ref(v___x_2926_);
if (v___x_2930_ == 0)
{
lean_object* v___x_2931_; 
lean_dec_ref(v_arg_2925_);
lean_dec_ref(v_arg_2924_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_inc(v___y_2900_);
lean_inc_ref(v___y_2899_);
lean_inc(v___y_2898_);
lean_inc_ref(v___y_2897_);
lean_inc(v___y_2896_);
lean_inc_ref(v___y_2895_);
lean_inc(v___y_2894_);
lean_inc_ref(v___y_2893_);
lean_inc(v___y_2892_);
lean_inc(v___y_2891_);
lean_inc(v___y_2890_);
lean_inc_ref(v_e_2888_);
v___x_2931_ = lean_apply_13(v_atom_2882_, v_e_2888_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_, lean_box(0));
if (lean_ptr_tag(v___x_2931_) == 0)
{
lean_object* v_a_2932_; 
v_a_2932_ = lean_ctor_get(v___x_2931_, 0);
lean_inc(v_a_2932_);
lean_dec_ref_known(v___x_2931_, 1);
v_a_2903_ = v_a_2932_;
goto v___jp_2902_;
}
else
{
lean_dec_ref(v_e_2888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2931_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2931_);
lean_dec_ref(v___x_2931_);
return _res;
}
}
else
{
lean_object* v___y_2933_; uint8_t v___y_2934_; 
lean_inc_ref(v_finishOr_x3f_2887_);
lean_inc_ref(v_skip_x3f_2885_);
lean_inc(v_or_2884_);
lean_inc(v_and_2883_);
lean_inc_ref(v_atom_2882_);
lean_inc_ref(v_skipConjunct_x3f_2886_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_2886_, v_atom_2882_, v_and_2883_, v_or_2884_, v_skip_x3f_2885_, v_finishOr_x3f_2887_, v_arg_2925_, v_a_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v___y_2933_ = _res.v0;
v___y_2934_ = _res.v1;
}
if (v___y_2934_ == 0)
{
lean_object* v___y_2935_; uint8_t v___y_2936_; 
lean_inc(v_and_2883_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_2886_, v_atom_2882_, v_and_2883_, v_or_2884_, v_skip_x3f_2885_, v_finishOr_x3f_2887_, v_arg_2924_, v_a_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v___y_2935_ = _res.v0;
v___y_2936_ = _res.v1;
}
if (v___y_2936_ == 0)
{
lean_object* v___x_2937_; 
v___x_2937_ = lean_apply_2(v_and_2883_, v___y_2933_, v___y_2935_);
v_a_2903_ = v___x_2937_;
goto v___jp_2902_;
}
else
{
lean_dec(v___y_2933_);
lean_dec_ref(v_e_2888_);
lean_dec(v_and_2883_);
struct lean_results_1 _res = {v___y_2935_, v___y_2936_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2924_);
lean_dec_ref(v_e_2888_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_dec_ref(v_atom_2882_);
struct lean_results_1 _res = {v___y_2933_, v___y_2934_};
return _res;
}
}
}
else
{
lean_object* v___y_2938_; uint8_t v___y_2939_; 
lean_dec_ref(v___x_2926_);
lean_inc_ref(v_finishOr_x3f_2887_);
lean_inc_ref(v_skipConjunct_x3f_2886_);
lean_inc_ref(v_skip_x3f_2885_);
lean_inc(v_or_2884_);
lean_inc(v_and_2883_);
lean_inc_ref(v_atom_2882_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_2882_, v_and_2883_, v_or_2884_, v_skip_x3f_2885_, v_skipConjunct_x3f_2886_, v_finishOr_x3f_2887_, v_arg_2925_, v_a_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v___y_2938_ = _res.v0;
v___y_2939_ = _res.v1;
}
if (v___y_2939_ == 0)
{
lean_object* v___x_2940_; 
lean_inc_ref(v_finishOr_x3f_2887_);
lean_inc(v___y_2938_);
v___x_2940_ = lean_apply_1(v_finishOr_x3f_2887_, v___y_2938_);
if (lean_obj_tag(v___x_2940_) == 1)
{
lean_object* v_val_2941_; 
lean_dec(v___y_2938_);
lean_dec_ref(v_arg_2924_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_dec_ref(v_atom_2882_);
v_val_2941_ = lean_ctor_get(v___x_2940_, 0);
lean_inc(v_val_2941_);
lean_dec_ref_known(v___x_2940_, 1);
v_a_2903_ = v_val_2941_;
goto v___jp_2902_;
}
else
{
lean_object* v___y_2942_; uint8_t v___y_2943_; 
lean_dec(v___x_2940_);
lean_inc(v_or_2884_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_2882_, v_and_2883_, v_or_2884_, v_skip_x3f_2885_, v_skipConjunct_x3f_2886_, v_finishOr_x3f_2887_, v_arg_2924_, v_a_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v___y_2942_ = _res.v0;
v___y_2943_ = _res.v1;
}
if (v___y_2943_ == 0)
{
lean_object* v___x_2944_; 
v___x_2944_ = lean_apply_2(v_or_2884_, v___y_2938_, v___y_2942_);
v_a_2903_ = v___x_2944_;
goto v___jp_2902_;
}
else
{
lean_dec(v___y_2938_);
lean_dec_ref(v_e_2888_);
lean_dec(v_or_2884_);
struct lean_results_1 _res = {v___y_2942_, v___y_2943_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_2924_);
lean_dec_ref(v_e_2888_);
lean_dec_ref(v_finishOr_x3f_2887_);
lean_dec_ref(v_skipConjunct_x3f_2886_);
lean_dec_ref(v_skip_x3f_2885_);
lean_dec(v_or_2884_);
lean_dec(v_and_2883_);
lean_dec_ref(v_atom_2882_);
struct lean_results_1 _res = {v___y_2938_, v___y_2939_};
return _res;
}
}
}
}
}
}
v___jp_2902_:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; uint8_t v_tag_2907_; 
v___x_2904_ = lean_st_ref_take(v_a_2889_);
lean_inc(v_a_2903_);
v___x_2905_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_2904_, v_e_2888_, v_a_2903_);
v___x_2906_ = lean_st_ref_put(v_a_2889_, v___x_2905_);
v_tag_2907_ = 0;
struct lean_results_1 _res = {v_a_2903_, v_tag_2907_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(lean_object* v_skipConjunct_x3f_2947_, lean_object* v_atom_2948_, lean_object* v_and_2949_, lean_object* v_or_2950_, lean_object* v_skip_x3f_2951_, lean_object* v_finishOr_x3f_2952_, lean_object* v_e_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_){
_start:
{
lean_object* v___x_2967_; 
lean_inc_ref(v_skipConjunct_x3f_2947_);
lean_inc_ref(v_e_2953_);
v___x_2967_ = lean_apply_1(v_skipConjunct_x3f_2947_, v_e_2953_);
if (lean_obj_tag(v___x_2967_) == 1)
{
lean_object* v_val_2968_; uint8_t v_tag_2969_; 
lean_dec_ref(v_e_2953_);
lean_dec_ref(v_finishOr_x3f_2952_);
lean_dec_ref(v_skip_x3f_2951_);
lean_dec(v_or_2950_);
lean_dec(v_and_2949_);
lean_dec_ref(v_atom_2948_);
lean_dec_ref(v_skipConjunct_x3f_2947_);
v_val_2968_ = lean_ctor_get(v___x_2967_, 0);
lean_inc(v_val_2968_);
lean_dec_ref_known(v___x_2967_, 1);
v_tag_2969_ = 0;
struct lean_results_1 _res = {v_val_2968_, v_tag_2969_};
return _res;
}
else
{
lean_dec(v___x_2967_);
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_2948_, v_and_2949_, v_or_2950_, v_skip_x3f_2951_, v_skipConjunct_x3f_2947_, v_finishOr_x3f_2952_, v_e_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_2972_ = _args[0];
lean_object* v_atom_2973_ = _args[1];
lean_object* v_and_2974_ = _args[2];
lean_object* v_or_2975_ = _args[3];
lean_object* v_skip_x3f_2976_ = _args[4];
lean_object* v_finishOr_x3f_2977_ = _args[5];
lean_object* v_e_2978_ = _args[6];
lean_object* v___y_2979_ = _args[7];
lean_object* v___y_2980_ = _args[8];
lean_object* v___y_2981_ = _args[9];
lean_object* v___y_2982_ = _args[10];
lean_object* v___y_2983_ = _args[11];
lean_object* v___y_2984_ = _args[12];
lean_object* v___y_2985_ = _args[13];
lean_object* v___y_2986_ = _args[14];
lean_object* v___y_2987_ = _args[15];
lean_object* v___y_2988_ = _args[16];
lean_object* v___y_2989_ = _args[17];
lean_object* v___y_2990_ = _args[18];
lean_object* v___y_2991_ = _args[19];
_start:
{
lean_object* v_res_2992_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_2972_, v_atom_2973_, v_and_2974_, v_or_2975_, v_skip_x3f_2976_, v_finishOr_x3f_2977_, v_e_2978_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
v_res_2992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2992_, 0, _res.v0);
}
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec(v___y_2984_);
lean_dec_ref(v___y_2983_);
lean_dec(v___y_2982_);
lean_dec(v___y_2981_);
lean_dec(v___y_2980_);
lean_dec(v___y_2979_);
return v_res_2992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_2993_ = _args[0];
lean_object* v_and_2994_ = _args[1];
lean_object* v_or_2995_ = _args[2];
lean_object* v_skip_x3f_2996_ = _args[3];
lean_object* v_skipConjunct_x3f_2997_ = _args[4];
lean_object* v_finishOr_x3f_2998_ = _args[5];
lean_object* v_e_2999_ = _args[6];
lean_object* v_a_3000_ = _args[7];
lean_object* v___y_3001_ = _args[8];
lean_object* v___y_3002_ = _args[9];
lean_object* v___y_3003_ = _args[10];
lean_object* v___y_3004_ = _args[11];
lean_object* v___y_3005_ = _args[12];
lean_object* v___y_3006_ = _args[13];
lean_object* v___y_3007_ = _args[14];
lean_object* v___y_3008_ = _args[15];
lean_object* v___y_3009_ = _args[16];
lean_object* v___y_3010_ = _args[17];
lean_object* v___y_3011_ = _args[18];
lean_object* v___y_3012_ = _args[19];
_start:
{
lean_object* v_res_3013_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_2993_, v_and_2994_, v_or_2995_, v_skip_x3f_2996_, v_skipConjunct_x3f_2997_, v_finishOr_x3f_2998_, v_e_2999_, v_a_3000_, v___y_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_, v___y_3010_, v___y_3011_);
v_res_3013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3013_, 0, _res.v0);
}
lean_dec(v___y_3011_);
lean_dec_ref(v___y_3010_);
lean_dec(v___y_3009_);
lean_dec_ref(v___y_3008_);
lean_dec(v___y_3007_);
lean_dec_ref(v___y_3006_);
lean_dec(v___y_3005_);
lean_dec_ref(v___y_3004_);
lean_dec(v___y_3003_);
lean_dec(v___y_3002_);
lean_dec(v___y_3001_);
lean_dec(v_a_3000_);
return v_res_3013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(lean_object* v_x_3014_){
_start:
{
lean_object* v___x_3015_; 
v___x_3015_ = lean_box(0);
return v___x_3015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed(lean_object* v_x_3016_){
_start:
{
lean_object* v_res_3017_; 
v_res_3017_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(v_x_3016_);
lean_dec(v_x_3016_);
return v_res_3017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(lean_object* v_atom_3020_, lean_object* v_and_3021_, lean_object* v_or_3022_, lean_object* v_e_3023_, lean_object* v_known_x3f_3024_, lean_object* v_a_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_){
_start:
{
lean_object* v___f_3038_; lean_object* v___f_3039_; 
v___f_3038_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0));
v___f_3039_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1));
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3020_, v_and_3021_, v_or_3022_, v_known_x3f_3024_, v___f_3038_, v___f_3039_, v_e_3023_, v_a_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3042_ = _args[0];
lean_object* v_and_3043_ = _args[1];
lean_object* v_or_3044_ = _args[2];
lean_object* v_e_3045_ = _args[3];
lean_object* v_known_x3f_3046_ = _args[4];
lean_object* v_a_3047_ = _args[5];
lean_object* v___y_3048_ = _args[6];
lean_object* v___y_3049_ = _args[7];
lean_object* v___y_3050_ = _args[8];
lean_object* v___y_3051_ = _args[9];
lean_object* v___y_3052_ = _args[10];
lean_object* v___y_3053_ = _args[11];
lean_object* v___y_3054_ = _args[12];
lean_object* v___y_3055_ = _args[13];
lean_object* v___y_3056_ = _args[14];
lean_object* v___y_3057_ = _args[15];
lean_object* v___y_3058_ = _args[16];
lean_object* v___y_3059_ = _args[17];
_start:
{
lean_object* v_res_3060_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3042_, v_and_3043_, v_or_3044_, v_e_3045_, v_known_x3f_3046_, v_a_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_);
v_res_3060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3060_, 0, _res.v0);
}
lean_dec(v___y_3058_);
lean_dec_ref(v___y_3057_);
lean_dec(v___y_3056_);
lean_dec_ref(v___y_3055_);
lean_dec(v___y_3054_);
lean_dec_ref(v___y_3053_);
lean_dec(v___y_3052_);
lean_dec_ref(v___y_3051_);
lean_dec(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec(v___y_3048_);
lean_dec(v_a_3047_);
return v_res_3060_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(lean_object* v_e_3067_, lean_object* v_supported_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_){
_start:
{
lean_object* v___x_3086_; uint8_t v___x_3087_; 
v___x_3086_ = l_Lean_Expr_cleanupAnnotations(v_e_3067_);
v___x_3087_ = l_Lean_Expr_isApp(v___x_3086_);
if (v___x_3087_ == 0)
{
lean_dec_ref(v___x_3086_);
lean_dec_ref(v_supported_3068_);
lean_dec_ref(v_e_3067_);
goto v___jp_3082_;
}
else
{
lean_object* v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3086_);
lean_dec_ref(v___x_3086_);
v___x_3089_ = l_Lean_Expr_isApp(v___x_3088_);
if (v___x_3089_ == 0)
{
lean_dec_ref(v___x_3088_);
lean_dec_ref(v_supported_3068_);
lean_dec_ref(v_e_3067_);
goto v___jp_3082_;
}
else
{
lean_object* v___x_3090_; lean_object* v___x_3091_; uint8_t v___x_3092_; 
v___x_3090_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3088_);
lean_dec_ref(v___x_3088_);
v___x_3091_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3092_ = l_Lean_Expr_isConstOf(v___x_3090_, v___x_3091_);
lean_dec_ref(v___x_3090_);
if (v___x_3092_ == 0)
{
lean_dec_ref(v_supported_3068_);
lean_dec_ref(v_e_3067_);
goto v___jp_3082_;
}
else
{
lean_object* v___f_3093_; lean_object* v___f_3094_; lean_object* v___f_3095_; lean_object* v___x_3096_; lean_object* v___y_3097_; uint8_t v___y_3098_; 
v___f_3093_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1));
v___f_3094_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2));
v___f_3095_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2), 2, 1);
lean_closure_set(v___f_3095_, 0, v_supported_3068_);
v___x_3096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v___x_3096_, v___f_3093_, v___f_3094_, v_e_3067_, v___f_3095_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v___y_3097_ = _res.v0;
v___y_3098_ = _res.v1;
}
if (v___y_3098_ == 0)
{
if (!lean_is_scalar(v___y_3097_))
{
uint8_t v_tag_3099_; lean_object* v___x_3100_; 
lean_dec_ref_known(v___y_3097_, 5);
v_tag_3099_ = 0;
v___x_3100_ = lean_box(v___x_3092_);
struct lean_results_1 _res = {v___x_3100_, v_tag_3099_};
return _res;
}
else
{
uint8_t v___x_3101_; uint8_t v_tag_3102_; lean_object* v___x_3103_; 
v___x_3101_ = 0;
v_tag_3102_ = 0;
v___x_3103_ = lean_box(v___x_3101_);
struct lean_results_1 _res = {v___x_3103_, v_tag_3102_};
return _res;
}
}
else
{
uint8_t v_tag_3104_; 
v_tag_3104_ = 1;
struct lean_results_1 _res = {v___y_3097_, v_tag_3104_};
return _res;
}
}
}
}
v___jp_3082_:
{
uint8_t v___x_3083_; uint8_t v_tag_3084_; lean_object* v___x_3085_; 
v___x_3083_ = 1;
v_tag_3084_ = 0;
v___x_3085_ = lean_box(v___x_3083_);
struct lean_results_1 _res = {v___x_3085_, v_tag_3084_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed(lean_object* v_e_3105_, lean_object* v_supported_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_){
_start:
{
lean_object* v_res_3120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(v_e_3105_, v_supported_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_);
v_res_3120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3120_, 0, _res.v0);
}
lean_dec(v_a_3118_);
lean_dec_ref(v_a_3117_);
lean_dec(v_a_3116_);
lean_dec_ref(v_a_3115_);
lean_dec(v_a_3114_);
lean_dec_ref(v_a_3113_);
lean_dec(v_a_3112_);
lean_dec_ref(v_a_3111_);
lean_dec(v_a_3110_);
lean_dec(v_a_3109_);
lean_dec(v_a_3108_);
lean_dec(v_a_3107_);
return v_res_3120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(lean_object* v_00_u03c3_3121_, lean_object* v_inst_3122_, lean_object* v_atom_3123_, lean_object* v_and_3124_, lean_object* v_or_3125_, lean_object* v_e_3126_, lean_object* v_known_x3f_3127_, lean_object* v_a_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_){
_start:
{
return l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3123_, v_and_3124_, v_or_3125_, v_e_3126_, v_known_x3f_3127_, v_a_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3143_ = _args[0];
lean_object* v_inst_3144_ = _args[1];
lean_object* v_atom_3145_ = _args[2];
lean_object* v_and_3146_ = _args[3];
lean_object* v_or_3147_ = _args[4];
lean_object* v_e_3148_ = _args[5];
lean_object* v_known_x3f_3149_ = _args[6];
lean_object* v_a_3150_ = _args[7];
lean_object* v___y_3151_ = _args[8];
lean_object* v___y_3152_ = _args[9];
lean_object* v___y_3153_ = _args[10];
lean_object* v___y_3154_ = _args[11];
lean_object* v___y_3155_ = _args[12];
lean_object* v___y_3156_ = _args[13];
lean_object* v___y_3157_ = _args[14];
lean_object* v___y_3158_ = _args[15];
lean_object* v___y_3159_ = _args[16];
lean_object* v___y_3160_ = _args[17];
lean_object* v___y_3161_ = _args[18];
lean_object* v___y_3162_ = _args[19];
_start:
{
lean_object* v_res_3163_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(v_00_u03c3_3143_, v_inst_3144_, v_atom_3145_, v_and_3146_, v_or_3147_, v_e_3148_, v_known_x3f_3149_, v_a_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_);
v_res_3163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3163_, 0, _res.v0);
}
lean_dec(v___y_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec(v___y_3155_);
lean_dec_ref(v___y_3154_);
lean_dec(v___y_3153_);
lean_dec(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec(v_a_3150_);
return v_res_3163_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(lean_object* v_00_u03c3_3164_, lean_object* v_inst_3165_, lean_object* v_atom_3166_, lean_object* v_and_3167_, lean_object* v_or_3168_, lean_object* v_skip_x3f_3169_, lean_object* v_skipConjunct_x3f_3170_, lean_object* v_finishOr_x3f_3171_, lean_object* v_e_3172_, lean_object* v_a_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3166_, v_and_3167_, v_or_3168_, v_skip_x3f_3169_, v_skipConjunct_x3f_3170_, v_finishOr_x3f_3171_, v_e_3172_, v_a_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3188_ = _args[0];
lean_object* v_inst_3189_ = _args[1];
lean_object* v_atom_3190_ = _args[2];
lean_object* v_and_3191_ = _args[3];
lean_object* v_or_3192_ = _args[4];
lean_object* v_skip_x3f_3193_ = _args[5];
lean_object* v_skipConjunct_x3f_3194_ = _args[6];
lean_object* v_finishOr_x3f_3195_ = _args[7];
lean_object* v_e_3196_ = _args[8];
lean_object* v_a_3197_ = _args[9];
lean_object* v___y_3198_ = _args[10];
lean_object* v___y_3199_ = _args[11];
lean_object* v___y_3200_ = _args[12];
lean_object* v___y_3201_ = _args[13];
lean_object* v___y_3202_ = _args[14];
lean_object* v___y_3203_ = _args[15];
lean_object* v___y_3204_ = _args[16];
lean_object* v___y_3205_ = _args[17];
lean_object* v___y_3206_ = _args[18];
lean_object* v___y_3207_ = _args[19];
lean_object* v___y_3208_ = _args[20];
lean_object* v___y_3209_ = _args[21];
_start:
{
lean_object* v_res_3210_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(v_00_u03c3_3188_, v_inst_3189_, v_atom_3190_, v_and_3191_, v_or_3192_, v_skip_x3f_3193_, v_skipConjunct_x3f_3194_, v_finishOr_x3f_3195_, v_e_3196_, v_a_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_);
v_res_3210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3210_, 0, _res.v0);
}
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
lean_dec(v___y_3204_);
lean_dec_ref(v___y_3203_);
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec(v___y_3200_);
lean_dec(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec(v_a_3197_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3211_, lean_object* v_m_3212_, lean_object* v_a_3213_, lean_object* v_b_3214_){
_start:
{
lean_object* v___x_3215_; 
v___x_3215_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v_m_3212_, v_a_3213_, v_b_3214_);
return v___x_3215_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3216_, lean_object* v_m_3217_, lean_object* v_a_3218_){
_start:
{
lean_object* v___x_3219_; 
v___x_3219_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3217_, v_a_3218_);
return v___x_3219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3220_, lean_object* v_m_3221_, lean_object* v_a_3222_){
_start:
{
lean_object* v_res_3223_; 
v_res_3223_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(v_00_u03b2_3220_, v_m_3221_, v_a_3222_);
lean_dec_ref(v_a_3222_);
lean_dec_ref(v_m_3221_);
return v_res_3223_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3224_, lean_object* v_a_3225_, lean_object* v_x_3226_){
_start:
{
uint8_t v___x_3227_; 
v___x_3227_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3225_, v_x_3226_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3228_, lean_object* v_a_3229_, lean_object* v_x_3230_){
_start:
{
uint8_t v_res_3231_; lean_object* v_r_3232_; 
v_res_3231_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_3228_, v_a_3229_, v_x_3230_);
lean_dec(v_x_3230_);
lean_dec_ref(v_a_3229_);
v_r_3232_ = lean_box(v_res_3231_);
return v_r_3232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3233_, lean_object* v_data_3234_){
_start:
{
lean_object* v___x_3235_; 
v___x_3235_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_data_3234_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3236_, lean_object* v_a_3237_, lean_object* v_b_3238_, lean_object* v_x_3239_){
_start:
{
lean_object* v___x_3240_; 
v___x_3240_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3237_, v_b_3238_, v_x_3239_);
return v___x_3240_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_3241_, lean_object* v_a_3242_, lean_object* v_x_3243_){
_start:
{
lean_object* v___x_3244_; 
v___x_3244_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3242_, v_x_3243_);
return v___x_3244_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_00_u03b2_3245_, lean_object* v_a_3246_, lean_object* v_x_3247_){
_start:
{
lean_object* v_res_3248_; 
v_res_3248_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(v_00_u03b2_3245_, v_a_3246_, v_x_3247_);
lean_dec(v_x_3247_);
lean_dec_ref(v_a_3246_);
return v_res_3248_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_3249_, lean_object* v_i_3250_, lean_object* v_source_3251_, lean_object* v_target_3252_){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_i_3250_, v_source_3251_, v_target_3252_);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_3254_, lean_object* v_x_3255_, lean_object* v_x_3256_){
_start:
{
lean_object* v___x_3257_; 
v___x_3257_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_x_3255_, v_x_3256_);
return v___x_3257_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(uint8_t v_a_3258_, uint8_t v_lia_3259_, lean_object* v_x_3260_){
_start:
{
lean_object* v_ordered_3261_; 
v_ordered_3261_ = lean_ctor_get(v_x_3260_, 0);
if (!lean_is_scalar(v_ordered_3261_))
{
return v_a_3258_;
}
else
{
return v_lia_3259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed(lean_object* v_a_3262_, lean_object* v_lia_3263_, lean_object* v_x_3264_){
_start:
{
uint8_t v_a_71049__boxed_3265_; uint8_t v_lia_boxed_3266_; uint8_t v_res_3267_; lean_object* v_r_3268_; 
v_a_71049__boxed_3265_ = lean_unbox(v_a_3262_);
v_lia_boxed_3266_ = lean_unbox(v_lia_3263_);
v_res_3267_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(v_a_71049__boxed_3265_, v_lia_boxed_3266_, v_x_3264_);
lean_dec_ref(v_x_3264_);
v_r_3268_ = lean_box(v_res_3267_);
return v_r_3268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(lean_object* v_a_3269_, lean_object* v_e_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_a_3269_, v_e_3270_, v___y_3273_, v___y_3274_, v___y_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed(lean_object* v_a_3286_, lean_object* v_e_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_){
_start:
{
lean_object* v_res_3301_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(v_a_3286_, v_e_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
v_res_3301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3301_, 0, _res.v0);
}
lean_dec(v___y_3299_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
return v_res_3301_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(lean_object* v_msg_3302_){
_start:
{
lean_object* v___x_3303_; lean_object* v___x_3304_; 
v___x_3303_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_instInhabitedAdmission;
v___x_3304_ = lean_panic_fn_borrowed(v___x_3303_, v_msg_3302_);
return v___x_3304_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; 
v___x_3308_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2));
v___x_3309_ = lean_unsigned_to_nat(11u);
v___x_3310_ = lean_unsigned_to_nat(163u);
v___x_3311_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1));
v___x_3312_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0));
v___x_3313_ = l_mkPanicMessageWithDecl(v___x_3312_, v___x_3311_, v___x_3310_, v___x_3309_, v___x_3308_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(lean_object* v_a_3314_, lean_object* v_x_3315_){
_start:
{
if (!lean_is_scalar(v_x_3315_))
{
lean_object* v_key_3318_; lean_object* v_value_3319_; lean_object* v_tail_3320_; uint8_t v___x_3321_; 
v_key_3318_ = lean_ctor_get(v_x_3315_, 0);
v_value_3319_ = lean_ctor_get(v_x_3315_, 1);
v_tail_3320_ = lean_ctor_get(v_x_3315_, 2);
v___x_3321_ = l_Lean_ExprStructEq_beq(v_key_3318_, v_a_3314_);
if (v___x_3321_ == 0)
{
v_x_3315_ = v_tail_3320_;
goto _start;
}
else
{
lean_inc(v_value_3319_);
return v_value_3319_;
}
}
else
{
lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3316_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3);
v___x_3317_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(v___x_3316_);
return v___x_3317_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___boxed(lean_object* v_a_3323_, lean_object* v_x_3324_){
_start:
{
lean_object* v_res_3325_; 
v_res_3325_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3323_, v_x_3324_);
lean_dec(v_x_3324_);
lean_dec_ref(v_a_3323_);
return v_res_3325_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(lean_object* v_m_3326_, lean_object* v_a_3327_){
_start:
{
lean_object* v_buckets_3328_; lean_object* v___x_3329_; uint64_t v___x_3330_; uint64_t v___x_3331_; uint64_t v___x_3332_; uint64_t v_fold_3333_; uint64_t v___x_3334_; uint64_t v___x_3335_; uint64_t v___x_3336_; size_t v___x_3337_; size_t v___x_3338_; size_t v___x_3339_; size_t v___x_3340_; size_t v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; 
v_buckets_3328_ = lean_ctor_get(v_m_3326_, 1);
v___x_3329_ = lean_array_get_size(v_buckets_3328_);
v___x_3330_ = l_Lean_ExprStructEq_hash(v_a_3327_);
v___x_3331_ = 32ULL;
v___x_3332_ = lean_uint64_shift_right(v___x_3330_, v___x_3331_);
v_fold_3333_ = lean_uint64_xor(v___x_3330_, v___x_3332_);
v___x_3334_ = 16ULL;
v___x_3335_ = lean_uint64_shift_right(v_fold_3333_, v___x_3334_);
v___x_3336_ = lean_uint64_xor(v_fold_3333_, v___x_3335_);
v___x_3337_ = lean_uint64_to_usize(v___x_3336_);
v___x_3338_ = lean_usize_of_nat(v___x_3329_);
v___x_3339_ = ((size_t)1ULL);
v___x_3340_ = lean_usize_sub(v___x_3338_, v___x_3339_);
v___x_3341_ = lean_usize_land(v___x_3337_, v___x_3340_);
v___x_3342_ = lean_array_uget_borrowed(v_buckets_3328_, v___x_3341_);
v___x_3343_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3327_, v___x_3342_);
return v___x_3343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1___boxed(lean_object* v_m_3344_, lean_object* v_a_3345_){
_start:
{
lean_object* v_res_3346_; 
v_res_3346_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_m_3344_, v_a_3345_);
lean_dec_ref(v_a_3345_);
lean_dec_ref(v_m_3344_);
return v_res_3346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(lean_object* v_val_3347_, lean_object* v_empty_3348_, lean_object* v_c_3349_){
_start:
{
lean_object* v___x_3350_; uint8_t v_conjunct_3351_; uint8_t v___x_3352_; uint8_t v___x_3353_; 
v___x_3350_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3347_, v_c_3349_);
v_conjunct_3351_ = lean_ctor_get_uint8(v___x_3350_, 1);
lean_dec_ref(v___x_3350_);
v___x_3352_ = 0;
v___x_3353_ = l_Lean_instBEqLBool_beq(v_conjunct_3351_, v___x_3352_);
if (v___x_3353_ == 0)
{
lean_object* v___x_3354_; 
lean_dec(v_empty_3348_);
v___x_3354_ = lean_box(0);
return v___x_3354_;
}
else
{
lean_object* v___x_3355_; 
v___x_3355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3355_, 0, v_empty_3348_);
return v___x_3355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed(lean_object* v_val_3356_, lean_object* v_empty_3357_, lean_object* v_c_3358_){
_start:
{
lean_object* v_res_3359_; 
v_res_3359_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(v_val_3356_, v_empty_3357_, v_c_3358_);
lean_dec_ref(v_c_3358_);
lean_dec_ref(v_val_3356_);
return v_res_3359_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(lean_object* v_val_3360_, lean_object* v_sub_3361_){
_start:
{
lean_object* v___x_3362_; 
v___x_3362_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_val_3360_, v_sub_3361_);
if (!lean_is_scalar(v___x_3362_))
{
lean_object* v_val_3364_; uint8_t v_supported_3365_; 
v_val_3364_ = lean_ctor_get(v___x_3362_, 0);
lean_inc(v_val_3364_);
lean_dec_ref_known(v___x_3362_, 1);
v_supported_3365_ = lean_ctor_get_uint8(v_val_3364_, 0);
lean_dec(v_val_3364_);
return v_supported_3365_;
}
else
{
uint8_t v___x_3363_; 
v___x_3363_ = 0;
return v___x_3363_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed(lean_object* v_val_3366_, lean_object* v_sub_3367_){
_start:
{
uint8_t v_res_3368_; lean_object* v_r_3369_; 
v_res_3368_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(v_val_3366_, v_sub_3367_);
lean_dec_ref(v_sub_3367_);
lean_dec_ref(v_val_3366_);
v_r_3369_ = lean_box(v_res_3368_);
return v_r_3369_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(lean_object* v_canContribute_3370_, lean_object* v_admitConjunct_3371_, lean_object* v_e_3372_, lean_object* v_a_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_){
_start:
{
uint8_t v_supported_3388_; lean_object* v___y_3389_; lean_object* v___x_3396_; lean_object* v_fst_3398_; lean_object* v_snd_3399_; lean_object* v___y_3407_; lean_object* v___x_3410_; 
v___x_3396_ = lean_st_ref_get(v_a_3373_);
v___x_3410_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3396_, v_e_3372_);
lean_dec(v___x_3396_);
if (lean_obj_tag(v___x_3410_) == 1)
{
lean_object* v_val_3411_; uint8_t v_tag_3412_; 
lean_dec_ref(v_e_3372_);
lean_dec_ref(v_admitConjunct_3371_);
lean_dec_ref(v_canContribute_3370_);
v_val_3411_ = lean_ctor_get(v___x_3410_, 0);
lean_inc(v_val_3411_);
lean_dec_ref_known(v___x_3410_, 1);
v_tag_3412_ = 0;
struct lean_results_1 _res = {v_val_3411_, v_tag_3412_};
return _res;
}
else
{
lean_object* v___x_3413_; uint8_t v___x_3414_; 
lean_dec(v___x_3410_);
v___x_3413_ = l_Lean_Expr_cleanupAnnotations(v_e_3372_);
v___x_3414_ = l_Lean_Expr_isApp(v___x_3413_);
if (v___x_3414_ == 0)
{
lean_dec_ref(v___x_3413_);
lean_dec_ref(v_admitConjunct_3371_);
v___y_3407_ = v_a_3373_;
goto v___jp_3406_;
}
else
{
lean_object* v___x_3415_; uint8_t v___x_3416_; 
v___x_3415_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3413_);
v___x_3416_ = l_Lean_Expr_isApp(v___x_3415_);
if (v___x_3416_ == 0)
{
lean_dec_ref(v___x_3415_);
lean_dec_ref(v___x_3413_);
lean_dec_ref(v_admitConjunct_3371_);
v___y_3407_ = v_a_3373_;
goto v___jp_3406_;
}
else
{
lean_object* v_arg_3417_; lean_object* v_arg_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; uint8_t v___x_3421_; 
v_arg_3417_ = lean_ctor_get(v___x_3413_, 1);
lean_inc_ref(v_arg_3417_);
lean_dec_ref(v___x_3413_);
v_arg_3418_ = lean_ctor_get(v___x_3415_, 1);
lean_inc_ref(v_arg_3418_);
v___x_3419_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3415_);
lean_dec_ref(v___x_3415_);
v___x_3420_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3421_ = l_Lean_Expr_isConstOf(v___x_3419_, v___x_3420_);
if (v___x_3421_ == 0)
{
lean_object* v___x_3422_; uint8_t v___x_3423_; 
v___x_3422_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3423_ = l_Lean_Expr_isConstOf(v___x_3419_, v___x_3422_);
lean_dec_ref(v___x_3419_);
if (v___x_3423_ == 0)
{
lean_dec_ref(v_arg_3418_);
lean_dec_ref(v_arg_3417_);
lean_dec_ref(v_admitConjunct_3371_);
v___y_3407_ = v_a_3373_;
goto v___jp_3406_;
}
else
{
lean_object* v___y_3424_; uint8_t v___y_3425_; 
lean_inc_ref(v_admitConjunct_3371_);
lean_inc_ref(v_canContribute_3370_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3370_, v_admitConjunct_3371_, v_arg_3418_, v_a_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
v___y_3424_ = _res.v0;
v___y_3425_ = _res.v1;
}
if (v___y_3425_ == 0)
{
lean_object* v___y_3426_; uint8_t v___y_3427_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3370_, v_admitConjunct_3371_, v_arg_3417_, v_a_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
v___y_3426_ = _res.v0;
v___y_3427_ = _res.v1;
}
if (v___y_3427_ == 0)
{
uint8_t v___x_3428_; 
v___x_3428_ = lean_unbox(v___y_3424_);
if (v___x_3428_ == 0)
{
uint8_t v___x_3429_; 
lean_dec(v___y_3424_);
v___x_3429_ = lean_unbox(v___y_3426_);
lean_dec(v___y_3426_);
v_supported_3388_ = v___x_3429_;
v___y_3389_ = v_a_3373_;
goto v___jp_3387_;
}
else
{
uint8_t v___x_3430_; 
lean_dec(v___y_3426_);
v___x_3430_ = lean_unbox(v___y_3424_);
lean_dec(v___y_3424_);
v_supported_3388_ = v___x_3430_;
v___y_3389_ = v_a_3373_;
goto v___jp_3387_;
}
}
else
{
uint8_t v_tag_3431_; 
lean_dec(v___y_3424_);
lean_dec_ref(v_e_3372_);
v_tag_3431_ = 1;
struct lean_results_1 _res = {v___y_3426_, v_tag_3431_};
return _res;
}
}
else
{
uint8_t v_tag_3432_; 
lean_dec_ref(v_arg_3417_);
lean_dec_ref(v_e_3372_);
lean_dec_ref(v_admitConjunct_3371_);
lean_dec_ref(v_canContribute_3370_);
v_tag_3432_ = 1;
struct lean_results_1 _res = {v___y_3424_, v_tag_3432_};
return _res;
}
}
}
else
{
uint32_t v___x_3433_; uint32_t v___x_3434_; uint8_t v___x_3435_; 
lean_dec_ref(v___x_3419_);
v___x_3433_ = l_Lean_Expr_approxDepth(v_arg_3418_);
v___x_3434_ = l_Lean_Expr_approxDepth(v_arg_3417_);
v___x_3435_ = lean_uint32_dec_le(v___x_3433_, v___x_3434_);
if (v___x_3435_ == 0)
{
v_fst_3398_ = v_arg_3417_;
v_snd_3399_ = v_arg_3418_;
goto v___jp_3397_;
}
else
{
v_fst_3398_ = v_arg_3418_;
v_snd_3399_ = v_arg_3417_;
goto v___jp_3397_;
}
}
}
}
}
v___jp_3387_:
{
uint8_t v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; uint8_t v_tag_3395_; 
v___x_3390_ = 2;
v___x_3391_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3391_, 0, v_supported_3388_);
lean_ctor_set_uint8(v___x_3391_, 1, v___x_3390_);
v___x_3392_ = lean_st_ref_take(v___y_3389_);
lean_inc_ref(v___x_3391_);
v___x_3393_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3392_, v_e_3372_, v___x_3391_);
v___x_3394_ = lean_st_ref_put(v___y_3389_, v___x_3393_);
v_tag_3395_ = 0;
struct lean_results_1 _res = {v___x_3391_, v_tag_3395_};
return _res;
}
v___jp_3397_:
{
lean_object* v___y_3400_; uint8_t v___y_3401_; 
lean_inc_ref(v_admitConjunct_3371_);
lean_inc_ref(v_canContribute_3370_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3370_, v_admitConjunct_3371_, v_fst_3398_, v_a_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
v___y_3400_ = _res.v0;
v___y_3401_ = _res.v1;
}
if (v___y_3401_ == 0)
{
uint8_t v_supported_3402_; 
v_supported_3402_ = lean_ctor_get_uint8(v___y_3400_, 0);
lean_dec(v___y_3400_);
if (v_supported_3402_ == 0)
{
lean_dec_ref(v_snd_3399_);
lean_dec_ref(v_admitConjunct_3371_);
lean_dec_ref(v_canContribute_3370_);
v_supported_3388_ = v_supported_3402_;
v___y_3389_ = v_a_3373_;
goto v___jp_3387_;
}
else
{
lean_object* v___y_3403_; uint8_t v___y_3404_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3370_, v_admitConjunct_3371_, v_snd_3399_, v_a_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
v___y_3403_ = _res.v0;
v___y_3404_ = _res.v1;
}
if (v___y_3404_ == 0)
{
uint8_t v_supported_3405_; 
v_supported_3405_ = lean_ctor_get_uint8(v___y_3403_, 0);
lean_dec(v___y_3403_);
v_supported_3388_ = v_supported_3405_;
v___y_3389_ = v_a_3373_;
goto v___jp_3387_;
}
else
{
lean_dec_ref(v_e_3372_);
struct lean_results_1 _res = {v___y_3403_, v___y_3404_};
return _res;
}
}
}
else
{
lean_dec_ref(v_snd_3399_);
lean_dec_ref(v_e_3372_);
lean_dec_ref(v_admitConjunct_3371_);
lean_dec_ref(v_canContribute_3370_);
struct lean_results_1 _res = {v___y_3400_, v___y_3401_};
return _res;
}
}
v___jp_3406_:
{
lean_object* v___x_3408_; uint8_t v___x_3409_; 
lean_inc_ref(v_e_3372_);
v___x_3408_ = lean_apply_1(v_canContribute_3370_, v_e_3372_);
v___x_3409_ = lean_unbox(v___x_3408_);
v_supported_3388_ = v___x_3409_;
v___y_3389_ = v___y_3407_;
goto v___jp_3387_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(lean_object* v_canContribute_3436_, lean_object* v_admitConjunct_3437_, lean_object* v_c_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_){
_start:
{
lean_object* v___y_3453_; uint8_t v___y_3454_; 
lean_inc_ref(v_c_3438_);
lean_inc_ref(v_admitConjunct_3437_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3436_, v_admitConjunct_3437_, v_c_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_);
v___y_3453_ = _res.v0;
v___y_3454_ = _res.v1;
}
if (v___y_3454_ == 0)
{
uint8_t v_supported_3455_; 
v_supported_3455_ = lean_ctor_get_uint8(v___y_3453_, 0);
if (v_supported_3455_ == 0)
{
uint8_t v_tag_3456_; lean_object* v___x_3457_; 
lean_dec(v___y_3453_);
lean_dec_ref(v_c_3438_);
lean_dec_ref(v_admitConjunct_3437_);
v_tag_3456_ = 0;
v___x_3457_ = lean_box(v_supported_3455_);
struct lean_results_1 _res = {v___x_3457_, v_tag_3456_};
return _res;
}
else
{
uint8_t v_conjunct_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3480_; 
v_conjunct_3458_ = lean_ctor_get_uint8(v___y_3453_, 1);
v_isSharedCheck_3480_ = !lean_is_exclusive(v___y_3453_);
if (v_isSharedCheck_3480_ == 0)
{
v___x_3460_ = v___y_3453_;
v_isShared_3461_ = v_isSharedCheck_3480_;
goto v_resetjp_3459_;
}
else
{
lean_dec(v___y_3453_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3480_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
switch(v_conjunct_3458_)
{
case 0:
{
uint8_t v___x_3462_; uint8_t v_tag_3463_; lean_object* v___x_3464_; 
lean_del_object(v___x_3460_);
lean_dec_ref(v_c_3438_);
lean_dec_ref(v_admitConjunct_3437_);
v___x_3462_ = 0;
v_tag_3463_ = 0;
v___x_3464_ = lean_box(v___x_3462_);
struct lean_results_1 _res = {v___x_3464_, v_tag_3463_};
return _res;
}
case 1:
{
uint8_t v_tag_3465_; lean_object* v___x_3466_; 
lean_del_object(v___x_3460_);
lean_dec_ref(v_c_3438_);
lean_dec_ref(v_admitConjunct_3437_);
v_tag_3465_ = 0;
v___x_3466_ = lean_box(v_supported_3455_);
struct lean_results_1 _res = {v___x_3466_, v_tag_3465_};
return _res;
}
case 2:
{
lean_object* v___x_3467_; lean_object* v___f_3468_; lean_object* v___x_3469_; 
v___x_3467_ = lean_st_ref_get(v___y_3439_);
v___f_3468_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3468_, 0, v___x_3467_);
lean_inc(v___y_3451_);
lean_inc_ref(v___y_3450_);
lean_inc(v___y_3449_);
lean_inc_ref(v___y_3448_);
lean_inc(v___y_3447_);
lean_inc_ref(v___y_3446_);
lean_inc(v___y_3445_);
lean_inc_ref(v___y_3444_);
lean_inc(v___y_3443_);
lean_inc(v___y_3442_);
lean_inc(v___y_3441_);
lean_inc(v___y_3440_);
lean_inc_ref(v_c_3438_);
v___x_3469_ = lean_apply_15(v_admitConjunct_3437_, v_c_3438_, v___f_3468_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, lean_box(0));
if (lean_ptr_tag(v___x_3469_) == 0)
{
lean_object* v_a_3470_; lean_object* v___x_3471_; uint8_t v___x_3472_; uint8_t v___x_3473_; lean_object* v___x_3475_; 
v_a_3470_ = lean_ctor_get(v___x_3469_, 0);
lean_inc(v_a_3470_);
lean_dec_ref_known(v___x_3469_, 1);
v___x_3471_ = lean_st_ref_take(v___y_3439_);
v___x_3472_ = lean_unbox(v_a_3470_);
v___x_3473_ = l_Lean_Bool_toLBool(v___x_3472_);
if (v_isShared_3461_ == 0)
{
v___x_3475_ = v___x_3460_;
goto v_reusejp_3474_;
}
else
{
lean_object* v_reuseFailAlloc_3479_; 
v_reuseFailAlloc_3479_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_3479_, 0, v_supported_3455_);
v___x_3475_ = v_reuseFailAlloc_3479_;
goto v_reusejp_3474_;
}
v_reusejp_3474_:
{
lean_object* v___x_3476_; lean_object* v___x_3477_; uint8_t v_tag_3478_; 
lean_ctor_set_uint8(v___x_3475_, 1, v___x_3473_);
v___x_3476_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3471_, v_c_3438_, v___x_3475_);
v___x_3477_ = lean_st_ref_put(v___y_3439_, v___x_3476_);
v_tag_3478_ = 0;
struct lean_results_1 _res = {v_a_3470_, v_tag_3478_};
return _res;
}
}
else
{
lean_del_object(v___x_3460_);
lean_dec_ref(v_c_3438_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3469_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3469_);
lean_dec_ref(v___x_3469_);
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
uint8_t v_tag_3481_; 
lean_dec_ref(v_c_3438_);
lean_dec_ref(v_admitConjunct_3437_);
v_tag_3481_ = 1;
struct lean_results_1 _res = {v___y_3453_, v_tag_3481_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1___boxed(lean_object** _args){
lean_object* v_canContribute_3482_ = _args[0];
lean_object* v_admitConjunct_3483_ = _args[1];
lean_object* v_c_3484_ = _args[2];
lean_object* v___y_3485_ = _args[3];
lean_object* v___y_3486_ = _args[4];
lean_object* v___y_3487_ = _args[5];
lean_object* v___y_3488_ = _args[6];
lean_object* v___y_3489_ = _args[7];
lean_object* v___y_3490_ = _args[8];
lean_object* v___y_3491_ = _args[9];
lean_object* v___y_3492_ = _args[10];
lean_object* v___y_3493_ = _args[11];
lean_object* v___y_3494_ = _args[12];
lean_object* v___y_3495_ = _args[13];
lean_object* v___y_3496_ = _args[14];
lean_object* v___y_3497_ = _args[15];
lean_object* v___y_3498_ = _args[16];
_start:
{
lean_object* v_res_3499_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3482_, v_admitConjunct_3483_, v_c_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_);
v_res_3499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3499_, 0, _res.v0);
}
lean_dec(v___y_3497_);
lean_dec_ref(v___y_3496_);
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec_ref(v___y_3490_);
lean_dec(v___y_3489_);
lean_dec(v___y_3488_);
lean_dec(v___y_3487_);
lean_dec(v___y_3486_);
lean_dec(v___y_3485_);
return v_res_3499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_canContribute_3500_ = _args[0];
lean_object* v_admitConjunct_3501_ = _args[1];
lean_object* v_e_3502_ = _args[2];
lean_object* v_a_3503_ = _args[3];
lean_object* v___y_3504_ = _args[4];
lean_object* v___y_3505_ = _args[5];
lean_object* v___y_3506_ = _args[6];
lean_object* v___y_3507_ = _args[7];
lean_object* v___y_3508_ = _args[8];
lean_object* v___y_3509_ = _args[9];
lean_object* v___y_3510_ = _args[10];
lean_object* v___y_3511_ = _args[11];
lean_object* v___y_3512_ = _args[12];
lean_object* v___y_3513_ = _args[13];
lean_object* v___y_3514_ = _args[14];
lean_object* v___y_3515_ = _args[15];
lean_object* v___y_3516_ = _args[16];
_start:
{
lean_object* v_res_3517_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3500_, v_admitConjunct_3501_, v_e_3502_, v_a_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_);
v_res_3517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3517_, 0, _res.v0);
}
lean_dec(v___y_3515_);
lean_dec_ref(v___y_3514_);
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec(v___y_3507_);
lean_dec(v___y_3506_);
lean_dec(v___y_3505_);
lean_dec(v___y_3504_);
lean_dec(v_a_3503_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(lean_object* v_val_3518_, lean_object* v_empty_3519_, lean_object* v_c_3520_){
_start:
{
lean_object* v___x_3521_; uint8_t v_supported_3522_; 
v___x_3521_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3518_, v_c_3520_);
v_supported_3522_ = lean_ctor_get_uint8(v___x_3521_, 0);
lean_dec_ref(v___x_3521_);
if (v_supported_3522_ == 0)
{
lean_object* v___x_3523_; 
v___x_3523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3523_, 0, v_empty_3519_);
return v___x_3523_;
}
else
{
lean_object* v___x_3524_; 
lean_dec(v_empty_3519_);
v___x_3524_ = lean_box(0);
return v___x_3524_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed(lean_object* v_val_3525_, lean_object* v_empty_3526_, lean_object* v_c_3527_){
_start:
{
lean_object* v_res_3528_; 
v_res_3528_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(v_val_3525_, v_empty_3526_, v_c_3527_);
lean_dec_ref(v_c_3527_);
lean_dec_ref(v_val_3525_);
return v_res_3528_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(lean_object* v_atom_3529_, lean_object* v_and_3530_, lean_object* v_or_3531_, lean_object* v_skip_x3f_3532_, lean_object* v_skipConjunct_x3f_3533_, lean_object* v_finishOr_x3f_3534_, lean_object* v_e_3535_, lean_object* v_a_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_){
_start:
{
lean_object* v_a_3551_; lean_object* v___x_3556_; lean_object* v___x_3557_; 
v___x_3556_ = lean_st_ref_get(v_a_3536_);
v___x_3557_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3556_, v_e_3535_);
lean_dec(v___x_3556_);
if (!lean_is_scalar(v___x_3557_))
{
lean_object* v_val_3593_; uint8_t v_tag_3594_; 
lean_dec_ref(v_e_3535_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_dec_ref(v_atom_3529_);
v_val_3593_ = lean_ctor_get(v___x_3557_, 0);
lean_inc(v_val_3593_);
lean_dec_ref_known(v___x_3557_, 1);
v_tag_3594_ = 0;
struct lean_results_1 _res = {v_val_3593_, v_tag_3594_};
return _res;
}
else
{
lean_object* v___x_3558_; 
lean_inc_ref(v_skip_x3f_3532_);
lean_inc_ref(v_e_3535_);
v___x_3558_ = lean_apply_1(v_skip_x3f_3532_, v_e_3535_);
if (lean_obj_tag(v___x_3558_) == 1)
{
lean_object* v_val_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; uint8_t v_tag_3563_; 
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_dec_ref(v_atom_3529_);
v_val_3559_ = lean_ctor_get(v___x_3558_, 0);
lean_inc_n(v_val_3559_, 2);
lean_dec_ref_known(v___x_3558_, 1);
v___x_3560_ = lean_st_ref_take(v_a_3536_);
v___x_3561_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3560_, v_e_3535_, v_val_3559_);
v___x_3562_ = lean_st_ref_put(v_a_3536_, v___x_3561_);
v_tag_3563_ = 0;
struct lean_results_1 _res = {v_val_3559_, v_tag_3563_};
return _res;
}
else
{
lean_object* v___x_3564_; uint8_t v___x_3565_; 
lean_dec(v___x_3558_);
v___x_3564_ = l_Lean_Expr_cleanupAnnotations(v_e_3535_);
v___x_3565_ = l_Lean_Expr_isApp(v___x_3564_);
if (v___x_3565_ == 0)
{
lean_object* v___x_3566_; 
lean_dec_ref(v___x_3564_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_inc(v___y_3548_);
lean_inc_ref(v___y_3547_);
lean_inc(v___y_3546_);
lean_inc_ref(v___y_3545_);
lean_inc(v___y_3544_);
lean_inc_ref(v___y_3543_);
lean_inc(v___y_3542_);
lean_inc_ref(v___y_3541_);
lean_inc(v___y_3540_);
lean_inc(v___y_3539_);
lean_inc(v___y_3538_);
lean_inc(v___y_3537_);
lean_inc_ref(v_e_3535_);
v___x_3566_ = lean_apply_14(v_atom_3529_, v_e_3535_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, lean_box(0));
if (lean_ptr_tag(v___x_3566_) == 0)
{
lean_object* v_a_3567_; 
v_a_3567_ = lean_ctor_get(v___x_3566_, 0);
lean_inc(v_a_3567_);
lean_dec_ref_known(v___x_3566_, 1);
v_a_3551_ = v_a_3567_;
goto v___jp_3550_;
}
else
{
lean_dec_ref(v_e_3535_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3566_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3566_);
lean_dec_ref(v___x_3566_);
return _res;
}
}
else
{
lean_object* v___x_3568_; uint8_t v___x_3569_; 
v___x_3568_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3564_);
v___x_3569_ = l_Lean_Expr_isApp(v___x_3568_);
if (v___x_3569_ == 0)
{
lean_object* v___x_3570_; 
lean_dec_ref(v___x_3568_);
lean_dec_ref(v___x_3564_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_inc(v___y_3548_);
lean_inc_ref(v___y_3547_);
lean_inc(v___y_3546_);
lean_inc_ref(v___y_3545_);
lean_inc(v___y_3544_);
lean_inc_ref(v___y_3543_);
lean_inc(v___y_3542_);
lean_inc_ref(v___y_3541_);
lean_inc(v___y_3540_);
lean_inc(v___y_3539_);
lean_inc(v___y_3538_);
lean_inc(v___y_3537_);
lean_inc_ref(v_e_3535_);
v___x_3570_ = lean_apply_14(v_atom_3529_, v_e_3535_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, lean_box(0));
if (lean_ptr_tag(v___x_3570_) == 0)
{
lean_object* v_a_3571_; 
v_a_3571_ = lean_ctor_get(v___x_3570_, 0);
lean_inc(v_a_3571_);
lean_dec_ref_known(v___x_3570_, 1);
v_a_3551_ = v_a_3571_;
goto v___jp_3550_;
}
else
{
lean_dec_ref(v_e_3535_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3570_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3570_);
lean_dec_ref(v___x_3570_);
return _res;
}
}
else
{
lean_object* v_arg_3572_; lean_object* v_arg_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; uint8_t v___x_3576_; 
v_arg_3572_ = lean_ctor_get(v___x_3564_, 1);
lean_inc_ref(v_arg_3572_);
lean_dec_ref(v___x_3564_);
v_arg_3573_ = lean_ctor_get(v___x_3568_, 1);
lean_inc_ref(v_arg_3573_);
v___x_3574_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3568_);
lean_dec_ref(v___x_3568_);
v___x_3575_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3576_ = l_Lean_Expr_isConstOf(v___x_3574_, v___x_3575_);
if (v___x_3576_ == 0)
{
lean_object* v___x_3577_; uint8_t v___x_3578_; 
v___x_3577_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3578_ = l_Lean_Expr_isConstOf(v___x_3574_, v___x_3577_);
lean_dec_ref(v___x_3574_);
if (v___x_3578_ == 0)
{
lean_object* v___x_3579_; 
lean_dec_ref(v_arg_3573_);
lean_dec_ref(v_arg_3572_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_inc(v___y_3548_);
lean_inc_ref(v___y_3547_);
lean_inc(v___y_3546_);
lean_inc_ref(v___y_3545_);
lean_inc(v___y_3544_);
lean_inc_ref(v___y_3543_);
lean_inc(v___y_3542_);
lean_inc_ref(v___y_3541_);
lean_inc(v___y_3540_);
lean_inc(v___y_3539_);
lean_inc(v___y_3538_);
lean_inc(v___y_3537_);
lean_inc_ref(v_e_3535_);
v___x_3579_ = lean_apply_14(v_atom_3529_, v_e_3535_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, lean_box(0));
if (lean_ptr_tag(v___x_3579_) == 0)
{
lean_object* v_a_3580_; 
v_a_3580_ = lean_ctor_get(v___x_3579_, 0);
lean_inc(v_a_3580_);
lean_dec_ref_known(v___x_3579_, 1);
v_a_3551_ = v_a_3580_;
goto v___jp_3550_;
}
else
{
lean_dec_ref(v_e_3535_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3579_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3579_);
lean_dec_ref(v___x_3579_);
return _res;
}
}
else
{
lean_object* v___y_3581_; uint8_t v___y_3582_; 
lean_inc_ref(v_finishOr_x3f_3534_);
lean_inc_ref(v_skip_x3f_3532_);
lean_inc(v_or_3531_);
lean_inc(v_and_3530_);
lean_inc_ref(v_atom_3529_);
lean_inc_ref(v_skipConjunct_x3f_3533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3533_, v_atom_3529_, v_and_3530_, v_or_3531_, v_skip_x3f_3532_, v_finishOr_x3f_3534_, v_arg_3573_, v_a_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_);
v___y_3581_ = _res.v0;
v___y_3582_ = _res.v1;
}
if (v___y_3582_ == 0)
{
lean_object* v___y_3583_; uint8_t v___y_3584_; 
lean_inc(v_and_3530_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3533_, v_atom_3529_, v_and_3530_, v_or_3531_, v_skip_x3f_3532_, v_finishOr_x3f_3534_, v_arg_3572_, v_a_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_);
v___y_3583_ = _res.v0;
v___y_3584_ = _res.v1;
}
if (v___y_3584_ == 0)
{
lean_object* v___x_3585_; 
v___x_3585_ = lean_apply_2(v_and_3530_, v___y_3581_, v___y_3583_);
v_a_3551_ = v___x_3585_;
goto v___jp_3550_;
}
else
{
lean_dec(v___y_3581_);
lean_dec_ref(v_e_3535_);
lean_dec(v_and_3530_);
struct lean_results_1 _res = {v___y_3583_, v___y_3584_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_3572_);
lean_dec_ref(v_e_3535_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_dec_ref(v_atom_3529_);
struct lean_results_1 _res = {v___y_3581_, v___y_3582_};
return _res;
}
}
}
else
{
lean_object* v___y_3586_; uint8_t v___y_3587_; 
lean_dec_ref(v___x_3574_);
lean_inc_ref(v_finishOr_x3f_3534_);
lean_inc_ref(v_skipConjunct_x3f_3533_);
lean_inc_ref(v_skip_x3f_3532_);
lean_inc(v_or_3531_);
lean_inc(v_and_3530_);
lean_inc_ref(v_atom_3529_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3529_, v_and_3530_, v_or_3531_, v_skip_x3f_3532_, v_skipConjunct_x3f_3533_, v_finishOr_x3f_3534_, v_arg_3573_, v_a_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_);
v___y_3586_ = _res.v0;
v___y_3587_ = _res.v1;
}
if (v___y_3587_ == 0)
{
lean_object* v___x_3588_; 
lean_inc_ref(v_finishOr_x3f_3534_);
lean_inc(v___y_3586_);
v___x_3588_ = lean_apply_1(v_finishOr_x3f_3534_, v___y_3586_);
if (lean_obj_tag(v___x_3588_) == 1)
{
lean_object* v_val_3589_; 
lean_dec(v___y_3586_);
lean_dec_ref(v_arg_3572_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_dec_ref(v_atom_3529_);
v_val_3589_ = lean_ctor_get(v___x_3588_, 0);
lean_inc(v_val_3589_);
lean_dec_ref_known(v___x_3588_, 1);
v_a_3551_ = v_val_3589_;
goto v___jp_3550_;
}
else
{
lean_object* v___y_3590_; uint8_t v___y_3591_; 
lean_dec(v___x_3588_);
lean_inc(v_or_3531_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3529_, v_and_3530_, v_or_3531_, v_skip_x3f_3532_, v_skipConjunct_x3f_3533_, v_finishOr_x3f_3534_, v_arg_3572_, v_a_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_);
v___y_3590_ = _res.v0;
v___y_3591_ = _res.v1;
}
if (v___y_3591_ == 0)
{
lean_object* v___x_3592_; 
v___x_3592_ = lean_apply_2(v_or_3531_, v___y_3586_, v___y_3590_);
v_a_3551_ = v___x_3592_;
goto v___jp_3550_;
}
else
{
lean_dec(v___y_3586_);
lean_dec_ref(v_e_3535_);
lean_dec(v_or_3531_);
struct lean_results_1 _res = {v___y_3590_, v___y_3591_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_3572_);
lean_dec_ref(v_e_3535_);
lean_dec_ref(v_finishOr_x3f_3534_);
lean_dec_ref(v_skipConjunct_x3f_3533_);
lean_dec_ref(v_skip_x3f_3532_);
lean_dec(v_or_3531_);
lean_dec(v_and_3530_);
lean_dec_ref(v_atom_3529_);
struct lean_results_1 _res = {v___y_3586_, v___y_3587_};
return _res;
}
}
}
}
}
}
v___jp_3550_:
{
lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; uint8_t v_tag_3555_; 
v___x_3552_ = lean_st_ref_take(v_a_3536_);
lean_inc(v_a_3551_);
v___x_3553_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3552_, v_e_3535_, v_a_3551_);
v___x_3554_ = lean_st_ref_put(v_a_3536_, v___x_3553_);
v_tag_3555_ = 0;
struct lean_results_1 _res = {v_a_3551_, v_tag_3555_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(lean_object* v_skipConjunct_x3f_3595_, lean_object* v_atom_3596_, lean_object* v_and_3597_, lean_object* v_or_3598_, lean_object* v_skip_x3f_3599_, lean_object* v_finishOr_x3f_3600_, lean_object* v_e_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_){
_start:
{
lean_object* v___x_3616_; 
lean_inc_ref(v_skipConjunct_x3f_3595_);
lean_inc_ref(v_e_3601_);
v___x_3616_ = lean_apply_1(v_skipConjunct_x3f_3595_, v_e_3601_);
if (lean_obj_tag(v___x_3616_) == 1)
{
lean_object* v_val_3617_; uint8_t v_tag_3618_; 
lean_dec_ref(v_e_3601_);
lean_dec_ref(v_finishOr_x3f_3600_);
lean_dec_ref(v_skip_x3f_3599_);
lean_dec(v_or_3598_);
lean_dec(v_and_3597_);
lean_dec_ref(v_atom_3596_);
lean_dec_ref(v_skipConjunct_x3f_3595_);
v_val_3617_ = lean_ctor_get(v___x_3616_, 0);
lean_inc(v_val_3617_);
lean_dec_ref_known(v___x_3616_, 1);
v_tag_3618_ = 0;
struct lean_results_1 _res = {v_val_3617_, v_tag_3618_};
return _res;
}
else
{
lean_dec(v___x_3616_);
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3596_, v_and_3597_, v_or_3598_, v_skip_x3f_3599_, v_skipConjunct_x3f_3595_, v_finishOr_x3f_3600_, v_e_3601_, v___y_3602_, v___y_3603_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_3621_ = _args[0];
lean_object* v_atom_3622_ = _args[1];
lean_object* v_and_3623_ = _args[2];
lean_object* v_or_3624_ = _args[3];
lean_object* v_skip_x3f_3625_ = _args[4];
lean_object* v_finishOr_x3f_3626_ = _args[5];
lean_object* v_e_3627_ = _args[6];
lean_object* v___y_3628_ = _args[7];
lean_object* v___y_3629_ = _args[8];
lean_object* v___y_3630_ = _args[9];
lean_object* v___y_3631_ = _args[10];
lean_object* v___y_3632_ = _args[11];
lean_object* v___y_3633_ = _args[12];
lean_object* v___y_3634_ = _args[13];
lean_object* v___y_3635_ = _args[14];
lean_object* v___y_3636_ = _args[15];
lean_object* v___y_3637_ = _args[16];
lean_object* v___y_3638_ = _args[17];
lean_object* v___y_3639_ = _args[18];
lean_object* v___y_3640_ = _args[19];
lean_object* v___y_3641_ = _args[20];
_start:
{
lean_object* v_res_3642_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3621_, v_atom_3622_, v_and_3623_, v_or_3624_, v_skip_x3f_3625_, v_finishOr_x3f_3626_, v_e_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_, v___y_3640_);
v_res_3642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3642_, 0, _res.v0);
}
lean_dec(v___y_3640_);
lean_dec_ref(v___y_3639_);
lean_dec(v___y_3638_);
lean_dec_ref(v___y_3637_);
lean_dec(v___y_3636_);
lean_dec_ref(v___y_3635_);
lean_dec(v___y_3634_);
lean_dec_ref(v___y_3633_);
lean_dec(v___y_3632_);
lean_dec(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec(v___y_3629_);
lean_dec(v___y_3628_);
return v_res_3642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_atom_3643_ = _args[0];
lean_object* v_and_3644_ = _args[1];
lean_object* v_or_3645_ = _args[2];
lean_object* v_skip_x3f_3646_ = _args[3];
lean_object* v_skipConjunct_x3f_3647_ = _args[4];
lean_object* v_finishOr_x3f_3648_ = _args[5];
lean_object* v_e_3649_ = _args[6];
lean_object* v_a_3650_ = _args[7];
lean_object* v___y_3651_ = _args[8];
lean_object* v___y_3652_ = _args[9];
lean_object* v___y_3653_ = _args[10];
lean_object* v___y_3654_ = _args[11];
lean_object* v___y_3655_ = _args[12];
lean_object* v___y_3656_ = _args[13];
lean_object* v___y_3657_ = _args[14];
lean_object* v___y_3658_ = _args[15];
lean_object* v___y_3659_ = _args[16];
lean_object* v___y_3660_ = _args[17];
lean_object* v___y_3661_ = _args[18];
lean_object* v___y_3662_ = _args[19];
lean_object* v___y_3663_ = _args[20];
_start:
{
lean_object* v_res_3664_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3643_, v_and_3644_, v_or_3645_, v_skip_x3f_3646_, v_skipConjunct_x3f_3647_, v_finishOr_x3f_3648_, v_e_3649_, v_a_3650_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_, v___y_3662_);
v_res_3664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3664_, 0, _res.v0);
}
lean_dec(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec(v___y_3660_);
lean_dec_ref(v___y_3659_);
lean_dec(v___y_3658_);
lean_dec_ref(v___y_3657_);
lean_dec(v___y_3656_);
lean_dec_ref(v___y_3655_);
lean_dec(v___y_3654_);
lean_dec(v___y_3653_);
lean_dec(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec(v_a_3650_);
return v_res_3664_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(lean_object* v_00_u03c3_3665_, lean_object* v_inst_3666_, lean_object* v_atom_3667_, lean_object* v_and_3668_, lean_object* v_or_3669_, lean_object* v_skip_x3f_3670_, lean_object* v_skipConjunct_x3f_3671_, lean_object* v_finishOr_x3f_3672_, lean_object* v_e_3673_, lean_object* v_a_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3667_, v_and_3668_, v_or_3669_, v_skip_x3f_3670_, v_skipConjunct_x3f_3671_, v_finishOr_x3f_3672_, v_e_3673_, v_a_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03c3_3690_ = _args[0];
lean_object* v_inst_3691_ = _args[1];
lean_object* v_atom_3692_ = _args[2];
lean_object* v_and_3693_ = _args[3];
lean_object* v_or_3694_ = _args[4];
lean_object* v_skip_x3f_3695_ = _args[5];
lean_object* v_skipConjunct_x3f_3696_ = _args[6];
lean_object* v_finishOr_x3f_3697_ = _args[7];
lean_object* v_e_3698_ = _args[8];
lean_object* v_a_3699_ = _args[9];
lean_object* v___y_3700_ = _args[10];
lean_object* v___y_3701_ = _args[11];
lean_object* v___y_3702_ = _args[12];
lean_object* v___y_3703_ = _args[13];
lean_object* v___y_3704_ = _args[14];
lean_object* v___y_3705_ = _args[15];
lean_object* v___y_3706_ = _args[16];
lean_object* v___y_3707_ = _args[17];
lean_object* v___y_3708_ = _args[18];
lean_object* v___y_3709_ = _args[19];
lean_object* v___y_3710_ = _args[20];
lean_object* v___y_3711_ = _args[21];
lean_object* v___y_3712_ = _args[22];
_start:
{
lean_object* v_res_3713_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(v_00_u03c3_3690_, v_inst_3691_, v_atom_3692_, v_and_3693_, v_or_3694_, v_skip_x3f_3695_, v_skipConjunct_x3f_3696_, v_finishOr_x3f_3697_, v_e_3698_, v_a_3699_, v___y_3700_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_);
v_res_3713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3713_, 0, _res.v0);
}
lean_dec(v___y_3711_);
lean_dec_ref(v___y_3710_);
lean_dec(v___y_3709_);
lean_dec_ref(v___y_3708_);
lean_dec(v___y_3707_);
lean_dec_ref(v___y_3706_);
lean_dec(v___y_3705_);
lean_dec_ref(v___y_3704_);
lean_dec(v___y_3703_);
lean_dec(v___y_3702_);
lean_dec(v___y_3701_);
lean_dec(v___y_3700_);
lean_dec(v_a_3699_);
return v_res_3713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0(lean_object* v_isEmpty_3714_, lean_object* v_empty_3715_, lean_object* v_x_3716_){
_start:
{
lean_object* v___x_3717_; uint8_t v___x_3718_; 
v___x_3717_ = lean_apply_1(v_isEmpty_3714_, v_x_3716_);
v___x_3718_ = lean_unbox(v___x_3717_);
if (v___x_3718_ == 0)
{
lean_object* v___x_3719_; 
lean_dec(v_empty_3715_);
v___x_3719_ = lean_box(0);
return v___x_3719_;
}
else
{
lean_object* v___x_3720_; 
v___x_3720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3720_, 0, v_empty_3715_);
return v___x_3720_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3721_ = lean_box(0);
v___x_3722_ = lean_unsigned_to_nat(16u);
v___x_3723_ = lean_mk_array(v___x_3722_, v___x_3721_);
return v___x_3723_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; 
v___x_3724_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0);
v___x_3725_ = lean_unsigned_to_nat(0u);
v___x_3726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3726_, 0, v___x_3725_);
lean_ctor_set(v___x_3726_, 1, v___x_3724_);
return v___x_3726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(lean_object* v_x_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_){
_start:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; 
v___x_3741_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_3742_ = lean_st_mk_ref(v___x_3741_);
lean_inc(v___y_3739_);
lean_inc_ref(v___y_3738_);
lean_inc(v___y_3737_);
lean_inc_ref(v___y_3736_);
lean_inc(v___y_3735_);
lean_inc_ref(v___y_3734_);
lean_inc(v___y_3733_);
lean_inc_ref(v___y_3732_);
lean_inc(v___y_3731_);
lean_inc(v___y_3730_);
lean_inc(v___y_3729_);
lean_inc(v___y_3728_);
lean_inc(v___x_3742_);
v___x_3743_ = lean_apply_14(v_x_3727_, v___x_3742_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, lean_box(0));
if (lean_ptr_tag(v___x_3743_) == 0)
{
lean_object* v_a_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; uint8_t v_tag_3747_; 
v_a_3744_ = lean_ctor_get(v___x_3743_, 0);
lean_inc(v_a_3744_);
lean_dec_ref_known(v___x_3743_, 1);
v___x_3745_ = lean_st_ref_get(v___x_3742_);
lean_dec(v___x_3742_);
v___x_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3746_, 0, v_a_3744_);
lean_ctor_set(v___x_3746_, 1, v___x_3745_);
v_tag_3747_ = 0;
struct lean_results_1 _res = {v___x_3746_, v_tag_3747_};
return _res;
}
else
{
lean_object* v_a_3748_; uint8_t v_tag_3749_; 
lean_dec(v___x_3742_);
v_a_3748_ = lean_ctor_get(v___x_3743_, 0);
lean_inc(v_a_3748_);
lean_dec_ref_known(v___x_3743_, 1);
v_tag_3749_ = 1;
struct lean_results_1 _res = {v_a_3748_, v_tag_3749_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___boxed(lean_object* v_x_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_){
_start:
{
lean_object* v_res_3764_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_, v___y_3757_, v___y_3758_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_);
v_res_3764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3764_, 0, _res.v0);
}
lean_dec(v___y_3762_);
lean_dec_ref(v___y_3761_);
lean_dec(v___y_3760_);
lean_dec_ref(v___y_3759_);
lean_dec(v___y_3758_);
lean_dec_ref(v___y_3757_);
lean_dec(v___y_3756_);
lean_dec_ref(v___y_3755_);
lean_dec(v___y_3754_);
lean_dec(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec(v___y_3751_);
return v_res_3764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(lean_object* v_canContribute_3765_, lean_object* v_empty_3766_, lean_object* v_isEmpty_3767_, lean_object* v_atom_3768_, lean_object* v_and_3769_, lean_object* v_or_3770_, lean_object* v_e_3771_, lean_object* v_admitConjunct_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_){
_start:
{
lean_object* v_finishOr_x3f_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___y_3789_; uint8_t v___y_3790_; 
lean_inc(v_empty_3766_);
v_finishOr_x3f_3786_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v_finishOr_x3f_3786_, 0, v_isEmpty_3767_);
lean_closure_set(v_finishOr_x3f_3786_, 1, v_empty_3766_);
v___x_3787_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_3788_ = lean_st_mk_ref(v___x_3787_);
lean_inc_ref(v_e_3771_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3765_, v_admitConjunct_3772_, v_e_3771_, v___x_3788_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_);
v___y_3789_ = _res.v0;
v___y_3790_ = _res.v1;
}
if (v___y_3790_ == 0)
{
lean_object* v___x_3791_; uint8_t v_supported_3792_; 
v___x_3791_ = lean_st_ref_get(v___x_3788_);
lean_dec(v___x_3788_);
v_supported_3792_ = lean_ctor_get_uint8(v___y_3789_, 0);
lean_dec(v___y_3789_);
if (v_supported_3792_ == 0)
{
lean_object* v___x_3793_; lean_object* v___x_3794_; uint8_t v_tag_3795_; 
lean_dec(v___x_3791_);
lean_dec_ref(v_finishOr_x3f_3786_);
lean_dec(v_or_3770_);
lean_dec(v_and_3769_);
lean_dec_ref(v_atom_3768_);
lean_inc(v_empty_3766_);
v___x_3793_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3787_, v_e_3771_, v_empty_3766_);
v___x_3794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3794_, 0, v_empty_3766_);
lean_ctor_set(v___x_3794_, 1, v___x_3793_);
v_tag_3795_ = 0;
struct lean_results_1 _res = {v___x_3794_, v_tag_3795_};
return _res;
}
else
{
lean_object* v_skip_x3f_3796_; lean_object* v_skipConjunct_x3f_3797_; lean_object* v___x_3798_; 
lean_inc(v_empty_3766_);
lean_inc(v___x_3791_);
v_skip_x3f_3796_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v_skip_x3f_3796_, 0, v___x_3791_);
lean_closure_set(v_skip_x3f_3796_, 1, v_empty_3766_);
v_skipConjunct_x3f_3797_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v_skipConjunct_x3f_3797_, 0, v___x_3791_);
lean_closure_set(v_skipConjunct_x3f_3797_, 1, v_empty_3766_);
v___x_3798_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed), 23, 9);
lean_closure_set(v___x_3798_, 0, lean_box(0));
lean_closure_set(v___x_3798_, 1, lean_box(0));
lean_closure_set(v___x_3798_, 2, v_atom_3768_);
lean_closure_set(v___x_3798_, 3, v_and_3769_);
lean_closure_set(v___x_3798_, 4, v_or_3770_);
lean_closure_set(v___x_3798_, 5, v_skip_x3f_3796_);
lean_closure_set(v___x_3798_, 6, v_skipConjunct_x3f_3797_);
lean_closure_set(v___x_3798_, 7, v_finishOr_x3f_3786_);
lean_closure_set(v___x_3798_, 8, v_e_3771_);
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v___x_3798_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_);
}
}
else
{
uint8_t v_tag_3801_; 
lean_dec(v___x_3788_);
lean_dec_ref(v_finishOr_x3f_3786_);
lean_dec_ref(v_e_3771_);
lean_dec(v_or_3770_);
lean_dec(v_and_3769_);
lean_dec_ref(v_atom_3768_);
lean_dec(v_empty_3766_);
v_tag_3801_ = 1;
struct lean_results_1 _res = {v___y_3789_, v_tag_3801_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_canContribute_3802_ = _args[0];
lean_object* v_empty_3803_ = _args[1];
lean_object* v_isEmpty_3804_ = _args[2];
lean_object* v_atom_3805_ = _args[3];
lean_object* v_and_3806_ = _args[4];
lean_object* v_or_3807_ = _args[5];
lean_object* v_e_3808_ = _args[6];
lean_object* v_admitConjunct_3809_ = _args[7];
lean_object* v___y_3810_ = _args[8];
lean_object* v___y_3811_ = _args[9];
lean_object* v___y_3812_ = _args[10];
lean_object* v___y_3813_ = _args[11];
lean_object* v___y_3814_ = _args[12];
lean_object* v___y_3815_ = _args[13];
lean_object* v___y_3816_ = _args[14];
lean_object* v___y_3817_ = _args[15];
lean_object* v___y_3818_ = _args[16];
lean_object* v___y_3819_ = _args[17];
lean_object* v___y_3820_ = _args[18];
lean_object* v___y_3821_ = _args[19];
lean_object* v___y_3822_ = _args[20];
_start:
{
lean_object* v_res_3823_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_3802_, v_empty_3803_, v_isEmpty_3804_, v_atom_3805_, v_and_3806_, v_or_3807_, v_e_3808_, v_admitConjunct_3809_, v___y_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_);
v_res_3823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3823_, 0, _res.v0);
}
lean_dec(v___y_3821_);
lean_dec_ref(v___y_3820_);
lean_dec(v___y_3819_);
lean_dec_ref(v___y_3818_);
lean_dec(v___y_3817_);
lean_dec_ref(v___y_3816_);
lean_dec(v___y_3815_);
lean_dec_ref(v___y_3814_);
lean_dec(v___y_3813_);
lean_dec(v___y_3812_);
lean_dec(v___y_3811_);
lean_dec(v___y_3810_);
return v_res_3823_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(lean_object* v_a_3824_, lean_object* v_v_3825_, lean_object* v_sub_3826_){
_start:
{
lean_object* v___x_3827_; 
v___x_3827_ = l_Lean_Meta_Grind_Formula_Summary_find_x3f___redArg(v_a_3824_, v_sub_3826_);
if (!lean_is_scalar(v___x_3827_))
{
lean_object* v_val_3829_; lean_object* v_lin_3830_; lean_object* v_k_3831_; lean_object* v___x_3832_; 
v_val_3829_ = lean_ctor_get(v___x_3827_, 0);
lean_inc(v_val_3829_);
lean_dec_ref_known(v___x_3827_, 1);
v_lin_3830_ = lean_ctor_get(v_v_3825_, 0);
v_k_3831_ = lean_ctor_get(v_v_3825_, 1);
v___x_3832_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_val_3829_, v_lin_3830_);
if (!lean_is_scalar(v___x_3832_))
{
lean_object* v_val_3834_; lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_3846_; 
v_val_3834_ = lean_ctor_get(v___x_3832_, 0);
v_isSharedCheck_3846_ = !lean_is_exclusive(v___x_3832_);
if (v_isSharedCheck_3846_ == 0)
{
v___x_3836_ = v___x_3832_;
v_isShared_3837_ = v_isSharedCheck_3846_;
goto v_resetjp_3835_;
}
else
{
lean_inc(v_val_3834_);
lean_dec(v___x_3832_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_3846_;
goto v_resetjp_3835_;
}
v_resetjp_3835_:
{
lean_object* v_snd_3838_; lean_object* v_k_3839_; lean_object* v_atom_3840_; uint8_t v___x_3841_; 
v_snd_3838_ = lean_ctor_get(v_val_3834_, 1);
lean_inc(v_snd_3838_);
lean_dec(v_val_3834_);
v_k_3839_ = lean_ctor_get(v_snd_3838_, 1);
lean_inc(v_k_3839_);
v_atom_3840_ = lean_ctor_get(v_snd_3838_, 2);
lean_inc_ref(v_atom_3840_);
lean_dec(v_snd_3838_);
v___x_3841_ = lean_int_dec_le(v_k_3831_, v_k_3839_);
lean_dec(v_k_3839_);
if (v___x_3841_ == 0)
{
lean_object* v___x_3842_; 
lean_dec_ref(v_atom_3840_);
lean_del_object(v___x_3836_);
v___x_3842_ = lean_box(0);
return v___x_3842_;
}
else
{
lean_object* v___x_3844_; 
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 0, v_atom_3840_);
v___x_3844_ = v___x_3836_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v_atom_3840_);
v___x_3844_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
return v___x_3844_;
}
}
}
}
else
{
lean_object* v___x_3833_; 
v___x_3833_ = lean_box(0);
return v___x_3833_;
}
}
else
{
lean_object* v___x_3828_; 
v___x_3828_ = lean_box(0);
return v___x_3828_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed(lean_object* v_a_3847_, lean_object* v_v_3848_, lean_object* v_sub_3849_){
_start:
{
lean_object* v_res_3850_; 
v_res_3850_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(v_a_3847_, v_v_3848_, v_sub_3849_);
lean_dec_ref(v_sub_3849_);
lean_dec_ref(v_v_3848_);
lean_dec_ref(v_a_3847_);
return v_res_3850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(lean_object* v_a_3859_, lean_object* v_e_3860_, lean_object* v_init_3861_, lean_object* v_x_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_){
_start:
{
lean_object* v_d_3875_; 
if (!lean_is_scalar(v_x_3862_))
{
lean_object* v_v_3878_; lean_object* v_l_3879_; lean_object* v_r_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___f_3883_; lean_object* v___y_3884_; uint8_t v___y_3885_; 
v_v_3878_ = lean_ctor_get(v_x_3862_, 2);
lean_inc_n(v_v_3878_, 2);
v_l_3879_ = lean_ctor_get(v_x_3862_, 3);
lean_inc(v_l_3879_);
v_r_3880_ = lean_ctor_get(v_x_3862_, 4);
lean_inc(v_r_3880_);
lean_dec_ref_known(v_x_3862_, 5);
v___x_3881_ = lean_box(0);
v___x_3882_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
lean_inc_ref_n(v_a_3859_, 2);
v___f_3883_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3883_, 0, v_a_3859_);
lean_closure_set(v___f_3883_, 1, v_v_3878_);
lean_inc_ref(v_e_3860_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_3859_, v_e_3860_, v_init_3861_, v_l_3879_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3884_ = _res.v0;
v___y_3885_ = _res.v1;
}
if (v___y_3885_ == 0)
{
if (lean_obj_tag(v___y_3884_) == 0)
{
lean_object* v_a_3886_; 
lean_dec_ref(v___f_3883_);
lean_dec(v_r_3880_);
lean_dec(v_v_3878_);
lean_dec_ref(v_e_3860_);
lean_dec_ref(v_a_3859_);
v_a_3886_ = lean_ctor_get(v___y_3884_, 0);
lean_inc(v_a_3886_);
lean_dec_ref_known(v___y_3884_, 1);
v_d_3875_ = v_a_3886_;
goto v___jp_3874_;
}
else
{
lean_object* v_lin_3887_; lean_object* v_k_3888_; lean_object* v___x_3890_; uint8_t v_isShared_3891_; uint8_t v_isSharedCheck_3907_; 
lean_dec_ref_known(v___y_3884_, 1);
v_lin_3887_ = lean_ctor_get(v_v_3878_, 0);
v_k_3888_ = lean_ctor_get(v_v_3878_, 1);
v_isSharedCheck_3907_ = !lean_is_exclusive(v_v_3878_);
if (v_isSharedCheck_3907_ == 0)
{
lean_object* v_unused_3908_; 
v_unused_3908_ = lean_ctor_get(v_v_3878_, 2);
lean_dec(v_unused_3908_);
v___x_3890_ = v_v_3878_;
v_isShared_3891_ = v_isSharedCheck_3907_;
goto v_resetjp_3889_;
}
else
{
lean_inc(v_k_3888_);
lean_inc(v_lin_3887_);
lean_dec(v_v_3878_);
v___x_3890_ = lean_box(0);
v_isShared_3891_ = v_isSharedCheck_3907_;
goto v_resetjp_3889_;
}
v_resetjp_3889_:
{
lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3895_; 
v___x_3892_ = l_Int_Internal_Linear_Poly_addConst(v_lin_3887_, v_k_3888_);
lean_dec(v_k_3888_);
lean_inc_ref(v_e_3860_);
v___x_3893_ = lean_alloc_ctor(17, 2, 0);
lean_ctor_set(v___x_3893_, 0, v_e_3860_);
lean_ctor_set(v___x_3893_, 1, v___f_3883_);
if (v_isShared_3891_ == 0)
{
lean_ctor_set(v___x_3890_, 2, v___x_3881_);
lean_ctor_set(v___x_3890_, 1, v___x_3893_);
lean_ctor_set(v___x_3890_, 0, v___x_3892_);
v___x_3895_ = v___x_3890_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_3906_; 
v_reuseFailAlloc_3906_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3906_, 0, v___x_3892_);
lean_ctor_set(v_reuseFailAlloc_3906_, 1, v___x_3893_);
lean_ctor_set(v_reuseFailAlloc_3906_, 2, v___x_3881_);
v___x_3895_ = v_reuseFailAlloc_3906_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
lean_object* v___x_3896_; 
v___x_3896_ = lean_grind_cutsat_assert_le(v___x_3895_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
if (lean_ptr_tag(v___x_3896_) == 0)
{
lean_object* v___y_3897_; uint8_t v___y_3898_; 
lean_dec_ref_known(v___x_3896_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v___y_3863_, v___y_3871_);
v___y_3897_ = _res.v0;
v___y_3898_ = _res.v1;
}
if (v___y_3898_ == 0)
{
uint8_t v___x_3899_; 
v___x_3899_ = lean_unbox(v___y_3897_);
lean_dec(v___y_3897_);
if (v___x_3899_ == 0)
{
v_init_3861_ = v___x_3882_;
v_x_3862_ = v_r_3880_;
goto _start;
}
else
{
lean_object* v___x_3902_; 
lean_dec(v_r_3880_);
lean_dec_ref(v_e_3860_);
lean_dec_ref(v_a_3859_);
v___x_3902_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2));
v_d_3875_ = v___x_3902_;
goto v___jp_3874_;
}
}
else
{
uint8_t v_tag_3903_; 
lean_dec(v_r_3880_);
lean_dec_ref(v_e_3860_);
lean_dec_ref(v_a_3859_);
v_tag_3903_ = 1;
struct lean_results_1 _res = {v___y_3897_, v_tag_3903_};
return _res;
}
}
else
{
lean_object* v_a_3904_; uint8_t v_tag_3905_; 
lean_dec(v_r_3880_);
lean_dec_ref(v_e_3860_);
lean_dec_ref(v_a_3859_);
v_a_3904_ = lean_ctor_get(v___x_3896_, 0);
lean_inc(v_a_3904_);
lean_dec_ref_known(v___x_3896_, 1);
v_tag_3905_ = 1;
struct lean_results_1 _res = {v_a_3904_, v_tag_3905_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___f_3883_);
lean_dec(v_r_3880_);
lean_dec(v_v_3878_);
lean_dec_ref(v_e_3860_);
lean_dec_ref(v_a_3859_);
struct lean_results_1 _res = {v___y_3884_, v___y_3885_};
return _res;
}
}
else
{
lean_object* v___x_3909_; uint8_t v_tag_3910_; 
lean_dec_ref(v_e_3860_);
lean_dec_ref(v_a_3859_);
v___x_3909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3909_, 0, v_init_3861_);
v_tag_3910_ = 0;
struct lean_results_1 _res = {v___x_3909_, v_tag_3910_};
return _res;
}
v___jp_3874_:
{
lean_object* v___x_3876_; uint8_t v_tag_3877_; 
v___x_3876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3876_, 0, v_d_3875_);
v_tag_3877_ = 0;
struct lean_results_1 _res = {v___x_3876_, v_tag_3877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___boxed(lean_object* v_a_3911_, lean_object* v_e_3912_, lean_object* v_init_3913_, lean_object* v_x_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_){
_start:
{
lean_object* v_res_3926_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_3911_, v_e_3912_, v_init_3913_, v_x_3914_, v___y_3915_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_, v___y_3921_, v___y_3922_, v___y_3923_, v___y_3924_);
v_res_3926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3926_, 0, _res.v0);
}
lean_dec(v___y_3924_);
lean_dec_ref(v___y_3923_);
lean_dec(v___y_3922_);
lean_dec_ref(v___y_3921_);
lean_dec(v___y_3920_);
lean_dec_ref(v___y_3919_);
lean_dec(v___y_3918_);
lean_dec_ref(v___y_3917_);
lean_dec(v___y_3916_);
lean_dec(v___y_3915_);
return v_res_3926_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4(void){
_start:
{
lean_object* v___x_3931_; lean_object* v___x_3932_; 
v___x_3931_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_3932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3932_, 0, v___x_3931_);
lean_ctor_set(v___x_3932_, 1, v___x_3931_);
return v___x_3932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(lean_object* v_e_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_){
_start:
{
lean_object* v___y_3945_; uint8_t v___y_3946_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_3936_);
v___y_3945_ = _res.v0;
v___y_3946_ = _res.v1;
}
if (v___y_3946_ == 0)
{
uint8_t v_lia_3947_; 
v_lia_3947_ = lean_ctor_get_uint8(v___y_3945_, sizeof(void*)*19 + 25);
lean_dec(v___y_3945_);
if (v_lia_3947_ == 0)
{
lean_object* v___x_3948_; uint8_t v_tag_3949_; 
lean_dec_ref(v_e_3933_);
v___x_3948_ = lean_box(0);
v_tag_3949_ = 0;
struct lean_results_1 _res = {v___x_3948_, v_tag_3949_};
return _res;
}
else
{
lean_object* v___y_3950_; uint8_t v___y_3951_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_3934_, v_a_3942_);
v___y_3950_ = _res.v0;
v___y_3951_ = _res.v1;
}
if (v___y_3951_ == 0)
{
uint8_t v___x_3952_; 
v___x_3952_ = lean_unbox(v___y_3950_);
if (v___x_3952_ == 0)
{
lean_object* v___x_3953_; lean_object* v___f_3954_; lean_object* v___y_3955_; uint8_t v___y_3956_; 
v___x_3953_ = lean_box(v_lia_3947_);
v___f_3954_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3954_, 0, v___y_3950_);
lean_closure_set(v___f_3954_, 1, v___x_3953_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_3933_, v_a_3934_);
v___y_3955_ = _res.v0;
v___y_3956_ = _res.v1;
}
if (v___y_3956_ == 0)
{
lean_object* v___f_3957_; lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___y_3967_; uint8_t v___y_3968_; 
v___f_3957_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed), 15, 1);
lean_closure_set(v___f_3957_, 0, v___y_3955_);
v___x_3958_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0));
v___x_3959_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_3960_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1));
v___x_3961_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2));
v___x_3962_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3));
v___x_3963_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_3964_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4);
v___x_3965_ = lean_st_mk_ref(v___x_3964_);
v___x_3966_ = lean_st_mk_ref(v___x_3963_);
lean_inc_ref(v_e_3933_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v___x_3958_, v___x_3959_, v___f_3954_, v___f_3957_, v___x_3960_, v___x_3961_, v_e_3933_, v___x_3962_, v___x_3966_, v___x_3965_, v_a_3934_, v_a_3935_, v_a_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_, v_a_3943_);
v___y_3967_ = _res.v0;
v___y_3968_ = _res.v1;
}
if (v___y_3968_ == 0)
{
lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___y_3971_; uint8_t v___y_3972_; 
v___x_3969_ = lean_st_ref_get(v___x_3966_);
lean_dec(v___x_3966_);
lean_dec(v___x_3969_);
v___x_3970_ = lean_st_ref_get(v___x_3965_);
lean_dec(v___x_3965_);
lean_dec(v___x_3970_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_3934_, v_a_3942_);
v___y_3971_ = _res.v0;
v___y_3972_ = _res.v1;
}
if (v___y_3972_ == 0)
{
uint8_t v___x_3973_; 
v___x_3973_ = lean_unbox(v___y_3971_);
lean_dec(v___y_3971_);
if (v___x_3973_ == 0)
{
lean_object* v_root_3974_; lean_object* v_ordered_3975_; lean_object* v___x_3976_; lean_object* v_a_3978_; lean_object* v___x_3983_; lean_object* v___y_3984_; uint8_t v___y_3985_; 
v_root_3974_ = lean_ctor_get(v___y_3967_, 0);
v_ordered_3975_ = lean_ctor_get(v_root_3974_, 0);
lean_inc(v_ordered_3975_);
v___x_3976_ = lean_box(0);
v___x_3983_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v___y_3967_, v_e_3933_, v___x_3983_, v_ordered_3975_, v_a_3934_, v_a_3935_, v_a_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_, v_a_3943_);
v___y_3984_ = _res.v0;
v___y_3985_ = _res.v1;
}
if (v___y_3985_ == 0)
{
lean_object* v_a_3986_; 
v_a_3986_ = lean_ctor_get(v___y_3984_, 0);
lean_inc(v_a_3986_);
lean_dec(v___y_3984_);
v_a_3978_ = v_a_3986_;
goto v___jp_3977_;
}
else
{
uint8_t v_tag_3987_; 
v_tag_3987_ = 1;
struct lean_results_1 _res = {v___y_3984_, v_tag_3987_};
return _res;
}
v___jp_3977_:
{
lean_object* v_fst_3979_; 
v_fst_3979_ = lean_ctor_get(v_a_3978_, 0);
lean_inc(v_fst_3979_);
lean_dec_ref(v_a_3978_);
if (!lean_is_scalar(v_fst_3979_))
{
lean_object* v_val_3981_; uint8_t v_tag_3982_; 
v_val_3981_ = lean_ctor_get(v_fst_3979_, 0);
lean_inc(v_val_3981_);
lean_dec_ref_known(v_fst_3979_, 1);
v_tag_3982_ = 0;
struct lean_results_1 _res = {v_val_3981_, v_tag_3982_};
return _res;
}
else
{
uint8_t v_tag_3980_; 
v_tag_3980_ = 0;
struct lean_results_1 _res = {v___x_3976_, v_tag_3980_};
return _res;
}
}
}
else
{
lean_object* v___x_3988_; uint8_t v_tag_3989_; 
lean_dec(v___y_3967_);
lean_dec_ref(v_e_3933_);
v___x_3988_ = lean_box(0);
v_tag_3989_ = 0;
struct lean_results_1 _res = {v___x_3988_, v_tag_3989_};
return _res;
}
}
else
{
uint8_t v_tag_3990_; 
lean_dec(v___y_3967_);
lean_dec_ref(v_e_3933_);
v_tag_3990_ = 1;
struct lean_results_1 _res = {v___y_3971_, v_tag_3990_};
return _res;
}
}
else
{
uint8_t v_tag_3991_; 
lean_dec(v___x_3966_);
lean_dec(v___x_3965_);
lean_dec_ref(v_e_3933_);
v_tag_3991_ = 1;
struct lean_results_1 _res = {v___y_3967_, v_tag_3991_};
return _res;
}
}
else
{
uint8_t v_tag_3992_; 
lean_dec_ref(v___f_3954_);
lean_dec_ref(v_e_3933_);
v_tag_3992_ = 1;
struct lean_results_1 _res = {v___y_3955_, v_tag_3992_};
return _res;
}
}
else
{
lean_object* v___x_3993_; uint8_t v_tag_3994_; 
lean_dec(v___y_3950_);
lean_dec_ref(v_e_3933_);
v___x_3993_ = lean_box(0);
v_tag_3994_ = 0;
struct lean_results_1 _res = {v___x_3993_, v_tag_3994_};
return _res;
}
}
else
{
uint8_t v_tag_3995_; 
lean_dec_ref(v_e_3933_);
v_tag_3995_ = 1;
struct lean_results_1 _res = {v___y_3950_, v_tag_3995_};
return _res;
}
}
}
else
{
uint8_t v_tag_3996_; 
lean_dec_ref(v_e_3933_);
v_tag_3996_ = 1;
struct lean_results_1 _res = {v___y_3945_, v_tag_3996_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___boxed(lean_object* v_e_3997_, lean_object* v_a_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_){
_start:
{
lean_object* v_res_4009_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(v_e_3997_, v_a_3998_, v_a_3999_, v_a_4000_, v_a_4001_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_);
v_res_4009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4009_, 0, _res.v0);
}
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec_ref(v_a_4004_);
lean_dec(v_a_4003_);
lean_dec_ref(v_a_4002_);
lean_dec(v_a_4001_);
lean_dec_ref(v_a_4000_);
lean_dec(v_a_3999_);
lean_dec(v_a_3998_);
return v_res_4009_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(lean_object* v_00_u03c3_4010_, lean_object* v_x_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___boxed(lean_object* v_00_u03c3_4027_, lean_object* v_x_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_){
_start:
{
lean_object* v_res_4042_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(v_00_u03c3_4027_, v_x_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_);
v_res_4042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4042_, 0, _res.v0);
}
lean_dec(v___y_4040_);
lean_dec_ref(v___y_4039_);
lean_dec(v___y_4038_);
lean_dec_ref(v___y_4037_);
lean_dec(v___y_4036_);
lean_dec_ref(v___y_4035_);
lean_dec(v___y_4034_);
lean_dec_ref(v___y_4033_);
lean_dec(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec(v___y_4030_);
lean_dec(v___y_4029_);
return v_res_4042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(lean_object* v_00_u03c3_4043_, lean_object* v_canContribute_4044_, lean_object* v_empty_4045_, lean_object* v_isEmpty_4046_, lean_object* v_atom_4047_, lean_object* v_and_4048_, lean_object* v_or_4049_, lean_object* v_e_4050_, lean_object* v_admitConjunct_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_){
_start:
{
return l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4044_, v_empty_4045_, v_isEmpty_4046_, v_atom_4047_, v_and_4048_, v_or_4049_, v_e_4050_, v_admitConjunct_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_4067_ = _args[0];
lean_object* v_canContribute_4068_ = _args[1];
lean_object* v_empty_4069_ = _args[2];
lean_object* v_isEmpty_4070_ = _args[3];
lean_object* v_atom_4071_ = _args[4];
lean_object* v_and_4072_ = _args[5];
lean_object* v_or_4073_ = _args[6];
lean_object* v_e_4074_ = _args[7];
lean_object* v_admitConjunct_4075_ = _args[8];
lean_object* v___y_4076_ = _args[9];
lean_object* v___y_4077_ = _args[10];
lean_object* v___y_4078_ = _args[11];
lean_object* v___y_4079_ = _args[12];
lean_object* v___y_4080_ = _args[13];
lean_object* v___y_4081_ = _args[14];
lean_object* v___y_4082_ = _args[15];
lean_object* v___y_4083_ = _args[16];
lean_object* v___y_4084_ = _args[17];
lean_object* v___y_4085_ = _args[18];
lean_object* v___y_4086_ = _args[19];
lean_object* v___y_4087_ = _args[20];
lean_object* v___y_4088_ = _args[21];
_start:
{
lean_object* v_res_4089_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(v_00_u03c3_4067_, v_canContribute_4068_, v_empty_4069_, v_isEmpty_4070_, v_atom_4071_, v_and_4072_, v_or_4073_, v_e_4074_, v_admitConjunct_4075_, v___y_4076_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_);
v_res_4089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4089_, 0, _res.v0);
}
lean_dec(v___y_4087_);
lean_dec_ref(v___y_4086_);
lean_dec(v___y_4085_);
lean_dec_ref(v___y_4084_);
lean_dec(v___y_4083_);
lean_dec_ref(v___y_4082_);
lean_dec(v___y_4081_);
lean_dec_ref(v___y_4080_);
lean_dec(v___y_4079_);
lean_dec(v___y_4078_);
lean_dec(v___y_4077_);
lean_dec(v___y_4076_);
return v_res_4089_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_TreeMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_TreeSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Formula(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_MonadCache(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_TreeMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_TreeSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Formula(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_MonadCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default = _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default);
l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds = _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* initialize_Std_Data_TreeMap_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_TreeSet_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Formula(uint8_t builtin);
lean_object* initialize_Lean_Util_MonadCache(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_TreeMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_TreeSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Formula(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_MonadCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull(builtin);
}
#ifdef __cplusplus
}
#endif
