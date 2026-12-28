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
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstLEInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstLENat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Expr_norm(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_addConst(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_mul(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_inter___at___00Std_DTreeMap_inter_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHSubInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstNegInt___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___boxed(lean_object**);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v_size_12_; lean_object* v_k_13_; lean_object* v_v_14_; lean_object* v_l_15_; lean_object* v_r_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_297_; 
v_size_12_ = lean_ctor_get(v_t_11_, 0);
v_k_13_ = lean_ctor_get(v_t_11_, 1);
v_v_14_ = lean_ctor_get(v_t_11_, 2);
v_l_15_ = lean_ctor_get(v_t_11_, 3);
v_r_16_ = lean_ctor_get(v_t_11_, 4);
v_isSharedCheck_297_ = !lean_is_exclusive(v_t_11_);
if (v_isSharedCheck_297_ == 0)
{
v___x_18_ = v_t_11_;
v_isShared_19_ = v_isSharedCheck_297_;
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
v_isShared_19_ = v_isSharedCheck_297_;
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
lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_101_; 
lean_inc(v_r_29_);
lean_inc(v_v_27_);
lean_inc(v_k_26_);
lean_inc(v_size_25_);
v_isSharedCheck_101_ = !lean_is_exclusive(v_impl_22_);
if (v_isSharedCheck_101_ == 0)
{
lean_object* v_unused_102_; lean_object* v_unused_103_; lean_object* v_unused_104_; lean_object* v_unused_105_; lean_object* v_unused_106_; 
v_unused_102_ = lean_ctor_get(v_impl_22_, 4);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v_impl_22_, 3);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v_impl_22_, 2);
lean_dec(v_unused_104_);
v_unused_105_ = lean_ctor_get(v_impl_22_, 1);
lean_dec(v_unused_105_);
v_unused_106_ = lean_ctor_get(v_impl_22_, 0);
lean_dec(v_unused_106_);
v___x_39_ = v_impl_22_;
v_isShared_40_ = v_isSharedCheck_101_;
goto v_resetjp_38_;
}
else
{
lean_dec(v_impl_22_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_101_;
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
lean_del_object(v___x_18_);
v___x_83_ = lean_nat_add(v___x_23_, v_size_24_);
v___x_84_ = lean_nat_add(v___x_83_, v_size_25_);
lean_dec(v_size_25_);
v___x_85_ = lean_nat_add(v___x_83_, v_size_41_);
lean_dec(v___x_83_);
lean_inc_ref(v_l_15_);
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
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_85_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_100_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_100_, 4, v_l_28_);
v___x_87_ = v_reuseFailAlloc_100_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_94_; 
v_isSharedCheck_94_ = !lean_is_exclusive(v_l_15_);
if (v_isSharedCheck_94_ == 0)
{
lean_object* v_unused_95_; lean_object* v_unused_96_; lean_object* v_unused_97_; lean_object* v_unused_98_; lean_object* v_unused_99_; 
v_unused_95_ = lean_ctor_get(v_l_15_, 4);
lean_dec(v_unused_95_);
v_unused_96_ = lean_ctor_get(v_l_15_, 3);
lean_dec(v_unused_96_);
v_unused_97_ = lean_ctor_get(v_l_15_, 2);
lean_dec(v_unused_97_);
v_unused_98_ = lean_ctor_get(v_l_15_, 1);
lean_dec(v_unused_98_);
v_unused_99_ = lean_ctor_get(v_l_15_, 0);
lean_dec(v_unused_99_);
v___x_89_ = v_l_15_;
v_isShared_90_ = v_isSharedCheck_94_;
goto v_resetjp_88_;
}
else
{
lean_dec(v_l_15_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_94_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_92_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_29_);
lean_ctor_set(v___x_89_, 3, v___x_87_);
lean_ctor_set(v___x_89_, 2, v_v_27_);
lean_ctor_set(v___x_89_, 1, v_k_26_);
lean_ctor_set(v___x_89_, 0, v___x_84_);
v___x_92_ = v___x_89_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_k_26_);
lean_ctor_set(v_reuseFailAlloc_93_, 2, v_v_27_);
lean_ctor_set(v_reuseFailAlloc_93_, 3, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_93_, 4, v_r_29_);
v___x_92_ = v_reuseFailAlloc_93_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
return v___x_92_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_107_; 
v_l_107_ = lean_ctor_get(v_impl_22_, 3);
lean_inc(v_l_107_);
if (!lean_is_scalar(v_l_107_))
{
lean_object* v_r_108_; lean_object* v_k_109_; lean_object* v_v_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_133_; 
v_r_108_ = lean_ctor_get(v_impl_22_, 4);
v_k_109_ = lean_ctor_get(v_impl_22_, 1);
v_v_110_ = lean_ctor_get(v_impl_22_, 2);
v_isSharedCheck_133_ = !lean_is_exclusive(v_impl_22_);
if (v_isSharedCheck_133_ == 0)
{
lean_object* v_unused_134_; lean_object* v_unused_135_; 
v_unused_134_ = lean_ctor_get(v_impl_22_, 3);
lean_dec(v_unused_134_);
v_unused_135_ = lean_ctor_get(v_impl_22_, 0);
lean_dec(v_unused_135_);
v___x_112_ = v_impl_22_;
v_isShared_113_ = v_isSharedCheck_133_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_r_108_);
lean_inc(v_v_110_);
lean_inc(v_k_109_);
lean_dec(v_impl_22_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_133_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v_k_114_; lean_object* v_v_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_129_; 
v_k_114_ = lean_ctor_get(v_l_107_, 1);
v_v_115_ = lean_ctor_get(v_l_107_, 2);
v_isSharedCheck_129_ = !lean_is_exclusive(v_l_107_);
if (v_isSharedCheck_129_ == 0)
{
lean_object* v_unused_130_; lean_object* v_unused_131_; lean_object* v_unused_132_; 
v_unused_130_ = lean_ctor_get(v_l_107_, 4);
lean_dec(v_unused_130_);
v_unused_131_ = lean_ctor_get(v_l_107_, 3);
lean_dec(v_unused_131_);
v_unused_132_ = lean_ctor_get(v_l_107_, 0);
lean_dec(v_unused_132_);
v___x_117_ = v_l_107_;
v_isShared_118_ = v_isSharedCheck_129_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_v_115_);
lean_inc(v_k_114_);
lean_dec(v_l_107_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_129_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_119_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_108_, 2);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 4, v_r_108_);
lean_ctor_set(v___x_117_, 3, v_r_108_);
lean_ctor_set(v___x_117_, 2, v_v_14_);
lean_ctor_set(v___x_117_, 1, v_k_13_);
lean_ctor_set(v___x_117_, 0, v___x_23_);
v___x_121_ = v___x_117_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_128_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_128_, 3, v_r_108_);
lean_ctor_set(v_reuseFailAlloc_128_, 4, v_r_108_);
v___x_121_ = v_reuseFailAlloc_128_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
lean_object* v___x_123_; 
lean_inc(v_r_108_);
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 3, v_r_108_);
lean_ctor_set(v___x_112_, 0, v___x_23_);
v___x_123_ = v___x_112_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v_k_109_);
lean_ctor_set(v_reuseFailAlloc_127_, 2, v_v_110_);
lean_ctor_set(v_reuseFailAlloc_127_, 3, v_r_108_);
lean_ctor_set(v_reuseFailAlloc_127_, 4, v_r_108_);
v___x_123_ = v_reuseFailAlloc_127_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
lean_object* v___x_125_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_123_);
lean_ctor_set(v___x_18_, 3, v___x_121_);
lean_ctor_set(v___x_18_, 2, v_v_115_);
lean_ctor_set(v___x_18_, 1, v_k_114_);
lean_ctor_set(v___x_18_, 0, v___x_119_);
v___x_125_ = v___x_18_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_k_114_);
lean_ctor_set(v_reuseFailAlloc_126_, 2, v_v_115_);
lean_ctor_set(v_reuseFailAlloc_126_, 3, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_126_, 4, v___x_123_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
return v___x_125_;
}
}
}
}
}
}
else
{
lean_object* v_r_136_; 
v_r_136_ = lean_ctor_get(v_impl_22_, 4);
lean_inc(v_r_136_);
if (!lean_is_scalar(v_r_136_))
{
lean_object* v_k_137_; lean_object* v_v_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_149_; 
v_k_137_ = lean_ctor_get(v_impl_22_, 1);
v_v_138_ = lean_ctor_get(v_impl_22_, 2);
v_isSharedCheck_149_ = !lean_is_exclusive(v_impl_22_);
if (v_isSharedCheck_149_ == 0)
{
lean_object* v_unused_150_; lean_object* v_unused_151_; lean_object* v_unused_152_; 
v_unused_150_ = lean_ctor_get(v_impl_22_, 4);
lean_dec(v_unused_150_);
v_unused_151_ = lean_ctor_get(v_impl_22_, 3);
lean_dec(v_unused_151_);
v_unused_152_ = lean_ctor_get(v_impl_22_, 0);
lean_dec(v_unused_152_);
v___x_140_ = v_impl_22_;
v_isShared_141_ = v_isSharedCheck_149_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_v_138_);
lean_inc(v_k_137_);
lean_dec(v_impl_22_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_149_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_142_; lean_object* v___x_144_; 
v___x_142_ = lean_unsigned_to_nat(3u);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 4, v_l_107_);
lean_ctor_set(v___x_140_, 2, v_v_14_);
lean_ctor_set(v___x_140_, 1, v_k_13_);
lean_ctor_set(v___x_140_, 0, v___x_23_);
v___x_144_ = v___x_140_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_148_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_148_, 3, v_l_107_);
lean_ctor_set(v_reuseFailAlloc_148_, 4, v_l_107_);
v___x_144_ = v_reuseFailAlloc_148_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v___x_146_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_136_);
lean_ctor_set(v___x_18_, 3, v___x_144_);
lean_ctor_set(v___x_18_, 2, v_v_138_);
lean_ctor_set(v___x_18_, 1, v_k_137_);
lean_ctor_set(v___x_18_, 0, v___x_142_);
v___x_146_ = v___x_18_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_k_137_);
lean_ctor_set(v_reuseFailAlloc_147_, 2, v_v_138_);
lean_ctor_set(v_reuseFailAlloc_147_, 3, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_147_, 4, v_r_136_);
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
else
{
lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_153_ = lean_unsigned_to_nat(2u);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_impl_22_);
lean_ctor_set(v___x_18_, 3, v_r_136_);
lean_ctor_set(v___x_18_, 0, v___x_153_);
v___x_155_ = v___x_18_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_156_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_156_, 3, v_r_136_);
lean_ctor_set(v_reuseFailAlloc_156_, 4, v_impl_22_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
else
{
lean_object* v___x_158_; 
lean_dec(v_v_14_);
lean_dec(v_k_13_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 2, v_v_10_);
lean_ctor_set(v___x_18_, 1, v_k_9_);
v___x_158_ = v___x_18_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_size_12_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_k_9_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v_v_10_);
lean_ctor_set(v_reuseFailAlloc_159_, 3, v_l_15_);
lean_ctor_set(v_reuseFailAlloc_159_, 4, v_r_16_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
else
{
lean_object* v_impl_160_; lean_object* v___x_161_; 
lean_dec(v_size_12_);
v_impl_160_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_k_9_, v_v_10_, v_l_15_);
v___x_161_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_16_))
{
lean_object* v_size_162_; lean_object* v_size_163_; lean_object* v_k_164_; lean_object* v_v_165_; lean_object* v_l_166_; lean_object* v_r_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v_size_162_ = lean_ctor_get(v_r_16_, 0);
v_size_163_ = lean_ctor_get(v_impl_160_, 0);
v_k_164_ = lean_ctor_get(v_impl_160_, 1);
v_v_165_ = lean_ctor_get(v_impl_160_, 2);
v_l_166_ = lean_ctor_get(v_impl_160_, 3);
v_r_167_ = lean_ctor_get(v_impl_160_, 4);
lean_inc(v_r_167_);
v___x_168_ = lean_unsigned_to_nat(3u);
v___x_169_ = lean_nat_mul(v___x_168_, v_size_162_);
v___x_170_ = lean_nat_dec_lt(v___x_169_, v_size_163_);
lean_dec(v___x_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_174_; 
lean_dec(v_r_167_);
v___x_171_ = lean_nat_add(v___x_161_, v_size_163_);
v___x_172_ = lean_nat_add(v___x_171_, v_size_162_);
lean_dec(v___x_171_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 3, v_impl_160_);
lean_ctor_set(v___x_18_, 0, v___x_172_);
v___x_174_ = v___x_18_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_impl_160_);
lean_ctor_set(v_reuseFailAlloc_175_, 4, v_r_16_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
else
{
lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_241_; 
lean_inc(v_l_166_);
lean_inc(v_v_165_);
lean_inc(v_k_164_);
lean_inc(v_size_163_);
v_isSharedCheck_241_ = !lean_is_exclusive(v_impl_160_);
if (v_isSharedCheck_241_ == 0)
{
lean_object* v_unused_242_; lean_object* v_unused_243_; lean_object* v_unused_244_; lean_object* v_unused_245_; lean_object* v_unused_246_; 
v_unused_242_ = lean_ctor_get(v_impl_160_, 4);
lean_dec(v_unused_242_);
v_unused_243_ = lean_ctor_get(v_impl_160_, 3);
lean_dec(v_unused_243_);
v_unused_244_ = lean_ctor_get(v_impl_160_, 2);
lean_dec(v_unused_244_);
v_unused_245_ = lean_ctor_get(v_impl_160_, 1);
lean_dec(v_unused_245_);
v_unused_246_ = lean_ctor_get(v_impl_160_, 0);
lean_dec(v_unused_246_);
v___x_177_ = v_impl_160_;
v_isShared_178_ = v_isSharedCheck_241_;
goto v_resetjp_176_;
}
else
{
lean_dec(v_impl_160_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_241_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v_size_179_; lean_object* v_size_180_; lean_object* v_k_181_; lean_object* v_v_182_; lean_object* v_l_183_; lean_object* v_r_184_; lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_size_179_ = lean_ctor_get(v_l_166_, 0);
v_size_180_ = lean_ctor_get(v_r_167_, 0);
v_k_181_ = lean_ctor_get(v_r_167_, 1);
v_v_182_ = lean_ctor_get(v_r_167_, 2);
v_l_183_ = lean_ctor_get(v_r_167_, 3);
v_r_184_ = lean_ctor_get(v_r_167_, 4);
v___x_185_ = lean_unsigned_to_nat(2u);
v___x_186_ = lean_nat_mul(v___x_185_, v_size_179_);
v___x_187_ = lean_nat_dec_lt(v_size_180_, v___x_186_);
lean_dec(v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_216_; 
lean_inc(v_r_184_);
lean_inc(v_l_183_);
lean_inc(v_v_182_);
lean_inc(v_k_181_);
v_isSharedCheck_216_ = !lean_is_exclusive(v_r_167_);
if (v_isSharedCheck_216_ == 0)
{
lean_object* v_unused_217_; lean_object* v_unused_218_; lean_object* v_unused_219_; lean_object* v_unused_220_; lean_object* v_unused_221_; 
v_unused_217_ = lean_ctor_get(v_r_167_, 4);
lean_dec(v_unused_217_);
v_unused_218_ = lean_ctor_get(v_r_167_, 3);
lean_dec(v_unused_218_);
v_unused_219_ = lean_ctor_get(v_r_167_, 2);
lean_dec(v_unused_219_);
v_unused_220_ = lean_ctor_get(v_r_167_, 1);
lean_dec(v_unused_220_);
v_unused_221_ = lean_ctor_get(v_r_167_, 0);
lean_dec(v_unused_221_);
v___x_189_ = v_r_167_;
v_isShared_190_ = v_isSharedCheck_216_;
goto v_resetjp_188_;
}
else
{
lean_dec(v_r_167_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_216_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___y_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v___x_204_; lean_object* v___y_206_; 
v___x_191_ = lean_nat_add(v___x_161_, v_size_163_);
lean_dec(v_size_163_);
v___x_192_ = lean_nat_add(v___x_191_, v_size_162_);
lean_dec(v___x_191_);
v___x_204_ = lean_nat_add(v___x_161_, v_size_179_);
if (!lean_is_scalar(v_l_183_))
{
lean_object* v_size_214_; 
v_size_214_ = lean_ctor_get(v_l_183_, 0);
lean_inc(v_size_214_);
v___y_206_ = v_size_214_;
goto v___jp_205_;
}
else
{
lean_object* v___x_215_; 
v___x_215_ = lean_unsigned_to_nat(0u);
v___y_206_ = v___x_215_;
goto v___jp_205_;
}
v___jp_193_:
{
lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_197_ = lean_nat_add(v___y_194_, v___y_196_);
lean_dec(v___y_196_);
lean_dec(v___y_194_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v_r_16_);
lean_ctor_set(v___x_189_, 3, v_r_184_);
lean_ctor_set(v___x_189_, 2, v_v_14_);
lean_ctor_set(v___x_189_, 1, v_k_13_);
lean_ctor_set(v___x_189_, 0, v___x_197_);
v___x_199_ = v___x_189_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_r_184_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_r_16_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 4, v___x_199_);
lean_ctor_set(v___x_177_, 3, v___y_195_);
lean_ctor_set(v___x_177_, 2, v_v_182_);
lean_ctor_set(v___x_177_, 1, v_k_181_);
lean_ctor_set(v___x_177_, 0, v___x_192_);
v___x_201_ = v___x_177_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_k_181_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_v_182_);
lean_ctor_set(v_reuseFailAlloc_202_, 3, v___y_195_);
lean_ctor_set(v_reuseFailAlloc_202_, 4, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
v___jp_205_:
{
lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_207_ = lean_nat_add(v___x_204_, v___y_206_);
lean_dec(v___y_206_);
lean_dec(v___x_204_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_l_183_);
lean_ctor_set(v___x_18_, 3, v_l_166_);
lean_ctor_set(v___x_18_, 2, v_v_165_);
lean_ctor_set(v___x_18_, 1, v_k_164_);
lean_ctor_set(v___x_18_, 0, v___x_207_);
v___x_209_ = v___x_18_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_207_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v_k_164_);
lean_ctor_set(v_reuseFailAlloc_213_, 2, v_v_165_);
lean_ctor_set(v_reuseFailAlloc_213_, 3, v_l_166_);
lean_ctor_set(v_reuseFailAlloc_213_, 4, v_l_183_);
v___x_209_ = v_reuseFailAlloc_213_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_210_; 
v___x_210_ = lean_nat_add(v___x_161_, v_size_162_);
if (!lean_is_scalar(v_r_184_))
{
lean_object* v_size_211_; 
v_size_211_ = lean_ctor_get(v_r_184_, 0);
lean_inc(v_size_211_);
v___y_194_ = v___x_210_;
v___y_195_ = v___x_209_;
v___y_196_ = v_size_211_;
goto v___jp_193_;
}
else
{
lean_object* v___x_212_; 
v___x_212_ = lean_unsigned_to_nat(0u);
v___y_194_ = v___x_210_;
v___y_195_ = v___x_209_;
v___y_196_ = v___x_212_;
goto v___jp_193_;
}
}
}
}
}
else
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_227_; 
lean_del_object(v___x_18_);
v___x_222_ = lean_nat_add(v___x_161_, v_size_163_);
lean_dec(v_size_163_);
v___x_223_ = lean_nat_add(v___x_222_, v_size_162_);
lean_dec(v___x_222_);
v___x_224_ = lean_nat_add(v___x_161_, v_size_162_);
v___x_225_ = lean_nat_add(v___x_224_, v_size_180_);
lean_dec(v___x_224_);
lean_inc_ref(v_r_16_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 4, v_r_16_);
lean_ctor_set(v___x_177_, 3, v_r_167_);
lean_ctor_set(v___x_177_, 2, v_v_14_);
lean_ctor_set(v___x_177_, 1, v_k_13_);
lean_ctor_set(v___x_177_, 0, v___x_225_);
v___x_227_ = v___x_177_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v_r_167_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v_r_16_);
v___x_227_ = v_reuseFailAlloc_240_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_234_; 
v_isSharedCheck_234_ = !lean_is_exclusive(v_r_16_);
if (v_isSharedCheck_234_ == 0)
{
lean_object* v_unused_235_; lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; lean_object* v_unused_239_; 
v_unused_235_ = lean_ctor_get(v_r_16_, 4);
lean_dec(v_unused_235_);
v_unused_236_ = lean_ctor_get(v_r_16_, 3);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_r_16_, 2);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_r_16_, 1);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_r_16_, 0);
lean_dec(v_unused_239_);
v___x_229_ = v_r_16_;
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
else
{
lean_dec(v_r_16_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_232_; 
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 4, v___x_227_);
lean_ctor_set(v___x_229_, 3, v_l_166_);
lean_ctor_set(v___x_229_, 2, v_v_165_);
lean_ctor_set(v___x_229_, 1, v_k_164_);
lean_ctor_set(v___x_229_, 0, v___x_223_);
v___x_232_ = v___x_229_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_k_164_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v_v_165_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v_l_166_);
lean_ctor_set(v_reuseFailAlloc_233_, 4, v___x_227_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_247_; 
v_l_247_ = lean_ctor_get(v_impl_160_, 3);
if (!lean_is_scalar(v_l_247_))
{
lean_object* v_r_248_; lean_object* v_k_249_; lean_object* v_v_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_261_; 
lean_inc_ref(v_l_247_);
v_r_248_ = lean_ctor_get(v_impl_160_, 4);
v_k_249_ = lean_ctor_get(v_impl_160_, 1);
v_v_250_ = lean_ctor_get(v_impl_160_, 2);
v_isSharedCheck_261_ = !lean_is_exclusive(v_impl_160_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_262_ = lean_ctor_get(v_impl_160_, 3);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_impl_160_, 0);
lean_dec(v_unused_263_);
v___x_252_ = v_impl_160_;
v_isShared_253_ = v_isSharedCheck_261_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_r_248_);
lean_inc(v_v_250_);
lean_inc(v_k_249_);
lean_dec(v_impl_160_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_261_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; lean_object* v___x_256_; 
v___x_254_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_248_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 3, v_r_248_);
lean_ctor_set(v___x_252_, 2, v_v_14_);
lean_ctor_set(v___x_252_, 1, v_k_13_);
lean_ctor_set(v___x_252_, 0, v___x_161_);
v___x_256_ = v___x_252_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_161_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_r_248_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_r_248_);
v___x_256_ = v_reuseFailAlloc_260_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_258_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_256_);
lean_ctor_set(v___x_18_, 3, v_l_247_);
lean_ctor_set(v___x_18_, 2, v_v_250_);
lean_ctor_set(v___x_18_, 1, v_k_249_);
lean_ctor_set(v___x_18_, 0, v___x_254_);
v___x_258_ = v___x_18_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_k_249_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_v_250_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_l_247_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v___x_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
else
{
lean_object* v_r_264_; 
v_r_264_ = lean_ctor_get(v_impl_160_, 4);
lean_inc(v_r_264_);
if (!lean_is_scalar(v_r_264_))
{
lean_object* v_k_265_; lean_object* v_v_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_289_; 
lean_inc(v_l_247_);
v_k_265_ = lean_ctor_get(v_impl_160_, 1);
v_v_266_ = lean_ctor_get(v_impl_160_, 2);
v_isSharedCheck_289_ = !lean_is_exclusive(v_impl_160_);
if (v_isSharedCheck_289_ == 0)
{
lean_object* v_unused_290_; lean_object* v_unused_291_; lean_object* v_unused_292_; 
v_unused_290_ = lean_ctor_get(v_impl_160_, 4);
lean_dec(v_unused_290_);
v_unused_291_ = lean_ctor_get(v_impl_160_, 3);
lean_dec(v_unused_291_);
v_unused_292_ = lean_ctor_get(v_impl_160_, 0);
lean_dec(v_unused_292_);
v___x_268_ = v_impl_160_;
v_isShared_269_ = v_isSharedCheck_289_;
goto v_resetjp_267_;
}
else
{
lean_inc(v_v_266_);
lean_inc(v_k_265_);
lean_dec(v_impl_160_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_289_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
lean_object* v_k_270_; lean_object* v_v_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_285_; 
v_k_270_ = lean_ctor_get(v_r_264_, 1);
v_v_271_ = lean_ctor_get(v_r_264_, 2);
v_isSharedCheck_285_ = !lean_is_exclusive(v_r_264_);
if (v_isSharedCheck_285_ == 0)
{
lean_object* v_unused_286_; lean_object* v_unused_287_; lean_object* v_unused_288_; 
v_unused_286_ = lean_ctor_get(v_r_264_, 4);
lean_dec(v_unused_286_);
v_unused_287_ = lean_ctor_get(v_r_264_, 3);
lean_dec(v_unused_287_);
v_unused_288_ = lean_ctor_get(v_r_264_, 0);
lean_dec(v_unused_288_);
v___x_273_ = v_r_264_;
v_isShared_274_ = v_isSharedCheck_285_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_v_271_);
lean_inc(v_k_270_);
lean_dec(v_r_264_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_285_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; lean_object* v___x_277_; 
v___x_275_ = lean_unsigned_to_nat(3u);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 4, v_l_247_);
lean_ctor_set(v___x_273_, 3, v_l_247_);
lean_ctor_set(v___x_273_, 2, v_v_266_);
lean_ctor_set(v___x_273_, 1, v_k_265_);
lean_ctor_set(v___x_273_, 0, v___x_161_);
v___x_277_ = v___x_273_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_161_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_k_265_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v_v_266_);
lean_ctor_set(v_reuseFailAlloc_284_, 3, v_l_247_);
lean_ctor_set(v_reuseFailAlloc_284_, 4, v_l_247_);
v___x_277_ = v_reuseFailAlloc_284_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
lean_object* v___x_279_; 
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 4, v_l_247_);
lean_ctor_set(v___x_268_, 2, v_v_14_);
lean_ctor_set(v___x_268_, 1, v_k_13_);
lean_ctor_set(v___x_268_, 0, v___x_161_);
v___x_279_ = v___x_268_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_161_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_283_, 3, v_l_247_);
lean_ctor_set(v_reuseFailAlloc_283_, 4, v_l_247_);
v___x_279_ = v_reuseFailAlloc_283_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
lean_object* v___x_281_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v___x_279_);
lean_ctor_set(v___x_18_, 3, v___x_277_);
lean_ctor_set(v___x_18_, 2, v_v_271_);
lean_ctor_set(v___x_18_, 1, v_k_270_);
lean_ctor_set(v___x_18_, 0, v___x_275_);
v___x_281_ = v___x_18_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_275_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v_k_270_);
lean_ctor_set(v_reuseFailAlloc_282_, 2, v_v_271_);
lean_ctor_set(v_reuseFailAlloc_282_, 3, v___x_277_);
lean_ctor_set(v_reuseFailAlloc_282_, 4, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
}
}
else
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_unsigned_to_nat(2u);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 4, v_r_264_);
lean_ctor_set(v___x_18_, 3, v_impl_160_);
lean_ctor_set(v___x_18_, 0, v___x_293_);
v___x_295_ = v___x_18_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_k_13_);
lean_ctor_set(v_reuseFailAlloc_296_, 2, v_v_14_);
lean_ctor_set(v_reuseFailAlloc_296_, 3, v_impl_160_);
lean_ctor_set(v_reuseFailAlloc_296_, 4, v_r_264_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = lean_unsigned_to_nat(1u);
v___x_299_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v_k_9_);
lean_ctor_set(v___x_299_, 2, v_v_10_);
lean_ctor_set(v___x_299_, 3, v_t_11_);
lean_ctor_set(v___x_299_, 4, v_t_11_);
return v___x_299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_x_300_, lean_object* v_x_301_, lean_object* v_x_302_, lean_object* v_x_303_){
_start:
{
lean_object* v_ks_304_; lean_object* v_vs_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_329_; 
v_ks_304_ = lean_ctor_get(v_x_300_, 0);
v_vs_305_ = lean_ctor_get(v_x_300_, 1);
v_isSharedCheck_329_ = !lean_is_exclusive(v_x_300_);
if (v_isSharedCheck_329_ == 0)
{
v___x_307_ = v_x_300_;
v_isShared_308_ = v_isSharedCheck_329_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_vs_305_);
lean_inc(v_ks_304_);
lean_dec(v_x_300_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_329_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = lean_array_get_size(v_ks_304_);
v___x_310_ = lean_nat_dec_lt(v_x_301_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_314_; 
lean_dec(v_x_301_);
v___x_311_ = lean_array_push(v_ks_304_, v_x_302_);
v___x_312_ = lean_array_push(v_vs_305_, v_x_303_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 1, v___x_312_);
lean_ctor_set(v___x_307_, 0, v___x_311_);
v___x_314_ = v___x_307_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_311_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v___x_312_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
}
}
else
{
lean_object* v_k_x27_316_; uint8_t v___x_317_; 
v_k_x27_316_ = lean_array_fget_borrowed(v_ks_304_, v_x_301_);
v___x_317_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_302_, v_k_x27_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_319_; 
if (v_isShared_308_ == 0)
{
v___x_319_ = v___x_307_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_ks_304_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_vs_305_);
v___x_319_ = v_reuseFailAlloc_323_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(1u);
v___x_321_ = lean_nat_add(v_x_301_, v___x_320_);
lean_dec(v_x_301_);
v_x_300_ = v___x_319_;
v_x_301_ = v___x_321_;
goto _start;
}
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_327_; 
v___x_324_ = lean_array_fset(v_ks_304_, v_x_301_, v_x_302_);
v___x_325_ = lean_array_fset(v_vs_305_, v_x_301_, v_x_303_);
lean_dec(v_x_301_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 1, v___x_325_);
lean_ctor_set(v___x_307_, 0, v___x_324_);
v___x_327_ = v___x_307_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v___x_325_);
v___x_327_ = v_reuseFailAlloc_328_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
return v___x_327_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(lean_object* v_n_330_, lean_object* v_k_331_, lean_object* v_v_332_){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_unsigned_to_nat(0u);
v___x_334_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(v_n_330_, v___x_333_, v_k_331_, v_v_332_);
return v___x_334_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(lean_object* v_x_336_, size_t v_x_337_, size_t v_x_338_, lean_object* v_x_339_, lean_object* v_x_340_){
_start:
{
if (lean_ptr_tag(v_x_336_) == 0)
{
lean_object* v_es_341_; size_t v___x_342_; size_t v___x_343_; lean_object* v_j_344_; lean_object* v___x_345_; uint8_t v___x_346_; 
v_es_341_ = lean_ctor_get(v_x_336_, 0);
v___x_342_ = ((size_t)31ULL);
v___x_343_ = lean_usize_land(v_x_337_, v___x_342_);
v_j_344_ = lean_usize_to_nat(v___x_343_);
v___x_345_ = lean_array_get_size(v_es_341_);
v___x_346_ = lean_nat_dec_lt(v_j_344_, v___x_345_);
if (v___x_346_ == 0)
{
lean_dec(v_j_344_);
lean_dec(v_x_340_);
lean_dec_ref(v_x_339_);
return v_x_336_;
}
else
{
lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_386_; 
lean_inc_ref(v_es_341_);
v_isSharedCheck_386_ = !lean_is_exclusive(v_x_336_);
if (v_isSharedCheck_386_ == 0)
{
lean_object* v_unused_387_; 
v_unused_387_ = lean_ctor_get(v_x_336_, 0);
lean_dec(v_unused_387_);
v___x_348_ = v_x_336_;
v_isShared_349_ = v_isSharedCheck_386_;
goto v_resetjp_347_;
}
else
{
lean_dec(v_x_336_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_386_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v_xs_350_; lean_object* v_v_351_; lean_object* v___x_352_; lean_object* v_xs_x27_353_; lean_object* v___y_355_; 
v_xs_350_ = lean_ensure_exclusive_array(v_es_341_);
v_v_351_ = lean_array_fget_borrowed(v_xs_350_, v_j_344_);
v___x_352_ = lean_box(0);
v_xs_x27_353_ = lean_array_fset_exclusive_no_dec(v_xs_350_, v_j_344_, v___x_352_);
switch(lean_obj_tag(v_v_351_))
{
case 0:
{
lean_object* v_key_360_; lean_object* v_val_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_371_; 
v_key_360_ = lean_ctor_get(v_v_351_, 0);
v_val_361_ = lean_ctor_get(v_v_351_, 1);
v_isSharedCheck_371_ = !lean_is_exclusive(v_v_351_);
if (v_isSharedCheck_371_ == 0)
{
v___x_363_ = v_v_351_;
v_isShared_364_ = v_isSharedCheck_371_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_val_361_);
lean_inc(v_key_360_);
lean_dec(v_v_351_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_371_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
uint8_t v___x_365_; 
v___x_365_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_339_, v_key_360_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; 
lean_del_object(v___x_363_);
v___x_366_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_360_, v_val_361_, v_x_339_, v_x_340_);
v___x_367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
v___y_355_ = v___x_367_;
goto v___jp_354_;
}
else
{
lean_object* v___x_369_; 
lean_dec(v_val_361_);
lean_dec(v_key_360_);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 1, v_x_340_);
lean_ctor_set(v___x_363_, 0, v_x_339_);
v___x_369_ = v___x_363_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_x_339_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_x_340_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
v___y_355_ = v___x_369_;
goto v___jp_354_;
}
}
}
}
case 1:
{
lean_object* v_node_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_384_; 
v_node_372_ = lean_ctor_get(v_v_351_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v_v_351_);
if (v_isSharedCheck_384_ == 0)
{
v___x_374_ = v_v_351_;
v_isShared_375_ = v_isSharedCheck_384_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_node_372_);
lean_dec(v_v_351_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_384_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; size_t v___x_379_; lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_376_ = ((size_t)5ULL);
v___x_377_ = lean_usize_shift_right(v_x_337_, v___x_376_);
v___x_378_ = ((size_t)1ULL);
v___x_379_ = lean_usize_add(v_x_338_, v___x_378_);
v___x_380_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_node_372_, v___x_377_, v___x_379_, v_x_339_, v_x_340_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v___x_380_);
v___x_382_ = v___x_374_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v___x_380_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
v___y_355_ = v___x_382_;
goto v___jp_354_;
}
}
}
default: 
{
lean_object* v___x_385_; 
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v_x_339_);
lean_ctor_set(v___x_385_, 1, v_x_340_);
v___y_355_ = v___x_385_;
goto v___jp_354_;
}
}
v___jp_354_:
{
lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_356_ = lean_array_fset(v_xs_x27_353_, v_j_344_, v___y_355_);
lean_dec(v_j_344_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_356_);
v___x_358_ = v___x_348_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
}
else
{
lean_object* v_ks_388_; lean_object* v_vs_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_407_; 
v_ks_388_ = lean_ctor_get(v_x_336_, 0);
v_vs_389_ = lean_ctor_get(v_x_336_, 1);
v_isSharedCheck_407_ = !lean_is_exclusive(v_x_336_);
if (v_isSharedCheck_407_ == 0)
{
v___x_391_ = v_x_336_;
v_isShared_392_ = v_isSharedCheck_407_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_vs_389_);
lean_inc(v_ks_388_);
lean_dec(v_x_336_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_407_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_ks_388_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_vs_389_);
v___x_394_ = v_reuseFailAlloc_406_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
lean_object* v_newNode_395_; size_t v___x_396_; uint8_t v___x_397_; 
v_newNode_395_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(v___x_394_, v_x_339_, v_x_340_);
v___x_396_ = ((size_t)7ULL);
v___x_397_ = lean_usize_dec_le(v___x_396_, v_x_338_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; 
v___x_398_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_395_);
v___x_399_ = lean_unsigned_to_nat(4u);
v___x_400_ = lean_nat_dec_lt(v___x_398_, v___x_399_);
lean_dec(v___x_398_);
if (v___x_400_ == 0)
{
lean_object* v_ks_401_; lean_object* v_vs_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_ks_401_ = lean_ctor_get(v_newNode_395_, 0);
lean_inc_ref(v_ks_401_);
v_vs_402_ = lean_ctor_get(v_newNode_395_, 1);
lean_inc_ref(v_vs_402_);
lean_dec_ref(v_newNode_395_);
v___x_403_ = lean_unsigned_to_nat(0u);
v___x_404_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0);
v___x_405_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_x_338_, v_ks_401_, v_vs_402_, v___x_403_, v___x_404_);
lean_dec_ref(v_vs_402_);
lean_dec_ref(v_ks_401_);
return v___x_405_;
}
else
{
return v_newNode_395_;
}
}
else
{
return v_newNode_395_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(size_t v_depth_408_, lean_object* v_keys_409_, lean_object* v_vals_410_, lean_object* v_i_411_, lean_object* v_entries_412_){
_start:
{
lean_object* v___x_413_; uint8_t v___x_414_; 
v___x_413_ = lean_array_get_size(v_keys_409_);
v___x_414_ = lean_nat_dec_lt(v_i_411_, v___x_413_);
if (v___x_414_ == 0)
{
lean_dec(v_i_411_);
return v_entries_412_;
}
else
{
lean_object* v_k_415_; lean_object* v_v_416_; uint64_t v___x_417_; size_t v_h_418_; size_t v___x_419_; lean_object* v___x_420_; size_t v___x_421_; size_t v___x_422_; size_t v___x_423_; size_t v_h_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v_k_415_ = lean_array_fget_borrowed(v_keys_409_, v_i_411_);
v_v_416_ = lean_array_fget_borrowed(v_vals_410_, v_i_411_);
v___x_417_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_k_415_);
v_h_418_ = lean_uint64_to_usize(v___x_417_);
v___x_419_ = ((size_t)5ULL);
v___x_420_ = lean_unsigned_to_nat(1u);
v___x_421_ = ((size_t)1ULL);
v___x_422_ = lean_usize_sub(v_depth_408_, v___x_421_);
v___x_423_ = lean_usize_mul(v___x_419_, v___x_422_);
v_h_424_ = lean_usize_shift_right(v_h_418_, v___x_423_);
v___x_425_ = lean_nat_add(v_i_411_, v___x_420_);
lean_dec(v_i_411_);
lean_inc(v_v_416_);
lean_inc(v_k_415_);
v___x_426_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_entries_412_, v_h_424_, v_depth_408_, v_k_415_, v_v_416_);
v_i_411_ = v___x_425_;
v_entries_412_ = v___x_426_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_depth_428_, lean_object* v_keys_429_, lean_object* v_vals_430_, lean_object* v_i_431_, lean_object* v_entries_432_){
_start:
{
size_t v_depth_boxed_433_; lean_object* v_res_434_; 
v_depth_boxed_433_ = lean_unbox_usize(v_depth_428_);
lean_dec(v_depth_428_);
v_res_434_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_depth_boxed_433_, v_keys_429_, v_vals_430_, v_i_431_, v_entries_432_);
lean_dec_ref(v_vals_430_);
lean_dec_ref(v_keys_429_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___boxed(lean_object* v_x_435_, lean_object* v_x_436_, lean_object* v_x_437_, lean_object* v_x_438_, lean_object* v_x_439_){
_start:
{
size_t v_x_1931__boxed_440_; size_t v_x_1932__boxed_441_; lean_object* v_res_442_; 
v_x_1931__boxed_440_ = lean_unbox_usize(v_x_436_);
lean_dec(v_x_436_);
v_x_1932__boxed_441_ = lean_unbox_usize(v_x_437_);
lean_dec(v_x_437_);
v_res_442_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_435_, v_x_1931__boxed_440_, v_x_1932__boxed_441_, v_x_438_, v_x_439_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(lean_object* v_x_443_, lean_object* v_x_444_, lean_object* v_x_445_){
_start:
{
uint64_t v___x_446_; size_t v___x_447_; size_t v___x_448_; lean_object* v___x_449_; 
v___x_446_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_444_);
v___x_447_ = lean_uint64_to_usize(v___x_446_);
v___x_448_ = ((size_t)1ULL);
v___x_449_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_443_, v___x_447_, v___x_448_, v_x_444_, v_x_445_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(lean_object* v_s_450_, lean_object* v_i_451_, lean_object* v_b_452_){
_start:
{
lean_object* v_ordered_453_; lean_object* v_index_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_464_; 
v_ordered_453_ = lean_ctor_get(v_s_450_, 0);
v_index_454_ = lean_ctor_get(v_s_450_, 1);
v_isSharedCheck_464_ = !lean_is_exclusive(v_s_450_);
if (v_isSharedCheck_464_ == 0)
{
v___x_456_ = v_s_450_;
v_isShared_457_ = v_isSharedCheck_464_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_index_454_);
lean_inc(v_ordered_453_);
lean_dec(v_s_450_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_464_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v_lin_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_462_; 
v_lin_458_ = lean_ctor_get(v_b_452_, 0);
lean_inc_ref(v_lin_458_);
lean_inc(v_i_451_);
v___x_459_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_i_451_, v_b_452_, v_ordered_453_);
v___x_460_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(v_index_454_, v_lin_458_, v_i_451_);
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 1, v___x_460_);
lean_ctor_set(v___x_456_, 0, v___x_459_);
v___x_462_ = v___x_456_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_459_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v___x_460_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0(lean_object* v_00_u03b2_465_, lean_object* v_k_466_, lean_object* v_v_467_, lean_object* v_t_468_, lean_object* v_hl_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_k_466_, v_v_467_, v_t_468_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1(lean_object* v_00_u03b2_471_, lean_object* v_x_472_, lean_object* v_x_473_, lean_object* v_x_474_){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(v_x_472_, v_x_473_, v_x_474_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(lean_object* v_00_u03b2_476_, lean_object* v_x_477_, size_t v_x_478_, size_t v_x_479_, lean_object* v_x_480_, lean_object* v_x_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_477_, v_x_478_, v_x_479_, v_x_480_, v_x_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___boxed(lean_object* v_00_u03b2_483_, lean_object* v_x_484_, lean_object* v_x_485_, lean_object* v_x_486_, lean_object* v_x_487_, lean_object* v_x_488_){
_start:
{
size_t v_x_2127__boxed_489_; size_t v_x_2128__boxed_490_; lean_object* v_res_491_; 
v_x_2127__boxed_489_ = lean_unbox_usize(v_x_485_);
lean_dec(v_x_485_);
v_x_2128__boxed_490_ = lean_unbox_usize(v_x_486_);
lean_dec(v_x_486_);
v_res_491_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(v_00_u03b2_483_, v_x_484_, v_x_2127__boxed_489_, v_x_2128__boxed_490_, v_x_487_, v_x_488_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_492_, lean_object* v_n_493_, lean_object* v_k_494_, lean_object* v_v_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(v_n_493_, v_k_494_, v_v_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_497_, size_t v_depth_498_, lean_object* v_keys_499_, lean_object* v_vals_500_, lean_object* v_heq_501_, lean_object* v_i_502_, lean_object* v_entries_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_depth_498_, v_keys_499_, v_vals_500_, v_i_502_, v_entries_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_505_, lean_object* v_depth_506_, lean_object* v_keys_507_, lean_object* v_vals_508_, lean_object* v_heq_509_, lean_object* v_i_510_, lean_object* v_entries_511_){
_start:
{
size_t v_depth_boxed_512_; lean_object* v_res_513_; 
v_depth_boxed_512_ = lean_unbox_usize(v_depth_506_);
lean_dec(v_depth_506_);
v_res_513_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(v_00_u03b2_505_, v_depth_boxed_512_, v_keys_507_, v_vals_508_, v_heq_509_, v_i_510_, v_entries_511_);
lean_dec_ref(v_vals_508_);
lean_dec_ref(v_keys_507_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_514_, lean_object* v_x_515_, lean_object* v_x_516_, lean_object* v_x_517_, lean_object* v_x_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(v_x_515_, v_x_516_, v_x_517_, v_x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(lean_object* v_t_520_, lean_object* v_k_521_){
_start:
{
if (!lean_is_scalar(v_t_520_))
{
lean_object* v_k_522_; lean_object* v_v_523_; lean_object* v_l_524_; lean_object* v_r_525_; uint8_t v___x_526_; 
v_k_522_ = lean_ctor_get(v_t_520_, 1);
v_v_523_ = lean_ctor_get(v_t_520_, 2);
v_l_524_ = lean_ctor_get(v_t_520_, 3);
v_r_525_ = lean_ctor_get(v_t_520_, 4);
v___x_526_ = lean_int_dec_lt(v_k_521_, v_k_522_);
if (v___x_526_ == 0)
{
uint8_t v___x_527_; 
v___x_527_ = lean_int_dec_eq(v_k_521_, v_k_522_);
if (v___x_527_ == 0)
{
v_t_520_ = v_r_525_;
goto _start;
}
else
{
lean_object* v___x_529_; 
lean_inc(v_v_523_);
v___x_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_529_, 0, v_v_523_);
return v___x_529_;
}
}
else
{
v_t_520_ = v_l_524_;
goto _start;
}
}
else
{
lean_object* v___x_531_; 
v___x_531_ = lean_box(0);
return v___x_531_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg___boxed(lean_object* v_t_532_, lean_object* v_k_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_532_, v_k_533_);
lean_dec(v_k_533_);
lean_dec(v_t_532_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_535_, lean_object* v_vals_536_, lean_object* v_i_537_, lean_object* v_k_538_){
_start:
{
lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_539_ = lean_array_get_size(v_keys_535_);
v___x_540_ = lean_nat_dec_lt(v_i_537_, v___x_539_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; 
lean_dec(v_i_537_);
v___x_541_ = lean_box(0);
return v___x_541_;
}
else
{
lean_object* v_k_x27_542_; uint8_t v___x_543_; 
v_k_x27_542_ = lean_array_fget_borrowed(v_keys_535_, v_i_537_);
v___x_543_ = l_Int_Internal_Linear_instBEqPoly_beq(v_k_538_, v_k_x27_542_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = lean_unsigned_to_nat(1u);
v___x_545_ = lean_nat_add(v_i_537_, v___x_544_);
lean_dec(v_i_537_);
v_i_537_ = v___x_545_;
goto _start;
}
else
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_array_fget_borrowed(v_vals_536_, v_i_537_);
lean_dec(v_i_537_);
lean_inc(v___x_547_);
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
return v___x_548_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_549_, lean_object* v_vals_550_, lean_object* v_i_551_, lean_object* v_k_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_549_, v_vals_550_, v_i_551_, v_k_552_);
lean_dec_ref(v_k_552_);
lean_dec_ref(v_vals_550_);
lean_dec_ref(v_keys_549_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_554_, size_t v_x_555_, lean_object* v_x_556_){
_start:
{
if (lean_ptr_tag(v_x_554_) == 0)
{
lean_object* v_es_557_; lean_object* v___x_558_; size_t v___x_559_; size_t v___x_560_; lean_object* v_j_561_; lean_object* v___x_562_; 
v_es_557_ = lean_ctor_get(v_x_554_, 0);
v___x_558_ = lean_box(2);
v___x_559_ = ((size_t)31ULL);
v___x_560_ = lean_usize_land(v_x_555_, v___x_559_);
v_j_561_ = lean_usize_to_nat(v___x_560_);
v___x_562_ = lean_array_get_borrowed(v___x_558_, v_es_557_, v_j_561_);
lean_dec(v_j_561_);
switch(lean_obj_tag(v___x_562_))
{
case 0:
{
lean_object* v_key_563_; lean_object* v_val_564_; uint8_t v___x_565_; 
v_key_563_ = lean_ctor_get(v___x_562_, 0);
v_val_564_ = lean_ctor_get(v___x_562_, 1);
v___x_565_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_556_, v_key_563_);
if (v___x_565_ == 0)
{
lean_object* v___x_566_; 
v___x_566_ = lean_box(0);
return v___x_566_;
}
else
{
lean_object* v___x_567_; 
lean_inc(v_val_564_);
v___x_567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_567_, 0, v_val_564_);
return v___x_567_;
}
}
case 1:
{
lean_object* v_node_568_; size_t v___x_569_; size_t v___x_570_; 
v_node_568_ = lean_ctor_get(v___x_562_, 0);
v___x_569_ = ((size_t)5ULL);
v___x_570_ = lean_usize_shift_right(v_x_555_, v___x_569_);
v_x_554_ = v_node_568_;
v_x_555_ = v___x_570_;
goto _start;
}
default: 
{
lean_object* v___x_572_; 
v___x_572_ = lean_box(0);
return v___x_572_;
}
}
}
else
{
lean_object* v_ks_573_; lean_object* v_vs_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_ks_573_ = lean_ctor_get(v_x_554_, 0);
v_vs_574_ = lean_ctor_get(v_x_554_, 1);
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_573_, v_vs_574_, v___x_575_, v_x_556_);
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_577_, lean_object* v_x_578_, lean_object* v_x_579_){
_start:
{
size_t v_x_302__boxed_580_; lean_object* v_res_581_; 
v_x_302__boxed_580_ = lean_unbox_usize(v_x_578_);
lean_dec(v_x_578_);
v_res_581_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_577_, v_x_302__boxed_580_, v_x_579_);
lean_dec_ref(v_x_579_);
lean_dec_ref(v_x_577_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(lean_object* v_x_582_, lean_object* v_x_583_){
_start:
{
uint64_t v___x_584_; size_t v___x_585_; lean_object* v___x_586_; 
v___x_584_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_583_);
v___x_585_ = lean_uint64_to_usize(v___x_584_);
v___x_586_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_582_, v___x_585_, v_x_583_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg___boxed(lean_object* v_x_587_, lean_object* v_x_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_587_, v_x_588_);
lean_dec_ref(v_x_588_);
lean_dec_ref(v_x_587_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(lean_object* v_s_590_, lean_object* v_lin_591_){
_start:
{
lean_object* v_ordered_592_; lean_object* v_index_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_613_; 
v_ordered_592_ = lean_ctor_get(v_s_590_, 0);
v_index_593_ = lean_ctor_get(v_s_590_, 1);
v_isSharedCheck_613_ = !lean_is_exclusive(v_s_590_);
if (v_isSharedCheck_613_ == 0)
{
v___x_595_ = v_s_590_;
v_isShared_596_ = v_isSharedCheck_613_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_index_593_);
lean_inc(v_ordered_592_);
lean_dec(v_s_590_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_613_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_597_; 
v___x_597_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_593_, v_lin_591_);
lean_dec_ref(v_index_593_);
if (!lean_is_scalar(v___x_597_))
{
lean_object* v_val_599_; lean_object* v___x_600_; 
v_val_599_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_val_599_);
lean_dec_ref_known(v___x_597_, 1);
v___x_600_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_ordered_592_, v_val_599_);
lean_dec(v_ordered_592_);
if (!lean_is_scalar(v___x_600_))
{
lean_object* v_val_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_612_; 
v_val_602_ = lean_ctor_get(v___x_600_, 0);
v_isSharedCheck_612_ = !lean_is_exclusive(v___x_600_);
if (v_isSharedCheck_612_ == 0)
{
v___x_604_ = v___x_600_;
v_isShared_605_ = v_isSharedCheck_612_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_val_602_);
lean_dec(v___x_600_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_612_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v___x_607_; 
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v_val_602_);
lean_ctor_set(v___x_595_, 0, v_val_599_);
v___x_607_ = v___x_595_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_val_599_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_val_602_);
v___x_607_ = v_reuseFailAlloc_611_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
lean_object* v___x_609_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 0, v___x_607_);
v___x_609_ = v___x_604_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_607_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
}
else
{
lean_object* v___x_601_; 
lean_dec(v_val_599_);
lean_del_object(v___x_595_);
v___x_601_ = lean_box(0);
return v___x_601_;
}
}
else
{
lean_object* v___x_598_; 
lean_del_object(v___x_595_);
lean_dec(v_ordered_592_);
v___x_598_ = lean_box(0);
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f___boxed(lean_object* v_s_614_, lean_object* v_lin_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_s_614_, v_lin_615_);
lean_dec_ref(v_lin_615_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(lean_object* v_00_u03b2_617_, lean_object* v_x_618_, lean_object* v_x_619_){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_618_, v_x_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_621_, lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(v_00_u03b2_621_, v_x_622_, v_x_623_);
lean_dec_ref(v_x_623_);
lean_dec_ref(v_x_622_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(lean_object* v_00_u03b4_625_, lean_object* v_t_626_, lean_object* v_k_627_){
_start:
{
lean_object* v___x_628_; 
v___x_628_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_626_, v_k_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___boxed(lean_object* v_00_u03b4_629_, lean_object* v_t_630_, lean_object* v_k_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(v_00_u03b4_629_, v_t_630_, v_k_631_);
lean_dec(v_k_631_);
lean_dec(v_t_630_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_633_, lean_object* v_x_634_, size_t v_x_635_, lean_object* v_x_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_634_, v_x_635_, v_x_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_638_, lean_object* v_x_639_, lean_object* v_x_640_, lean_object* v_x_641_){
_start:
{
size_t v_x_411__boxed_642_; lean_object* v_res_643_; 
v_x_411__boxed_642_ = lean_unbox_usize(v_x_640_);
lean_dec(v_x_640_);
v_res_643_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(v_00_u03b2_638_, v_x_639_, v_x_411__boxed_642_, v_x_641_);
lean_dec_ref(v_x_641_);
lean_dec_ref(v_x_639_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_644_, lean_object* v_keys_645_, lean_object* v_vals_646_, lean_object* v_heq_647_, lean_object* v_i_648_, lean_object* v_k_649_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_645_, v_vals_646_, v_i_648_, v_k_649_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_651_, lean_object* v_keys_652_, lean_object* v_vals_653_, lean_object* v_heq_654_, lean_object* v_i_655_, lean_object* v_k_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_651_, v_keys_652_, v_vals_653_, v_heq_654_, v_i_655_, v_k_656_);
lean_dec_ref(v_k_656_);
lean_dec_ref(v_vals_653_);
lean_dec_ref(v_keys_652_);
return v_res_657_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(lean_object* v_00_u03b1_664_){
_start:
{
lean_object* v___x_665_; uint8_t v___x_666_; 
v___x_665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_666_ = l_Lean_Expr_isConstOf(v_00_u03b1_664_, v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_667_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3));
v___x_668_ = l_Lean_Expr_isConstOf(v_00_u03b1_664_, v___x_667_);
return v___x_668_;
}
else
{
return v___x_666_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___boxed(lean_object* v_00_u03b1_669_){
_start:
{
uint8_t v_res_670_; lean_object* v_r_671_; 
v_res_670_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_00_u03b1_669_);
lean_dec_ref(v_00_u03b1_669_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(lean_object* v_e_680_){
_start:
{
lean_object* v___x_681_; uint8_t v___x_682_; 
v___x_681_ = l_Lean_Expr_cleanupAnnotations(v_e_680_);
v___x_682_ = l_Lean_Expr_isApp(v___x_681_);
if (v___x_682_ == 0)
{
lean_dec_ref(v___x_681_);
return v___x_682_;
}
else
{
lean_object* v___x_683_; uint8_t v___x_684_; 
v___x_683_ = l_Lean_Expr_appFnCleanup___redArg(v___x_681_);
lean_dec_ref(v___x_681_);
v___x_684_ = l_Lean_Expr_isApp(v___x_683_);
if (v___x_684_ == 0)
{
lean_dec_ref(v___x_683_);
return v___x_684_;
}
else
{
lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_685_ = l_Lean_Expr_appFnCleanup___redArg(v___x_683_);
lean_dec_ref(v___x_683_);
v___x_686_ = l_Lean_Expr_isApp(v___x_685_);
if (v___x_686_ == 0)
{
lean_dec_ref(v___x_685_);
return v___x_686_;
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_687_ = l_Lean_Expr_appFnCleanup___redArg(v___x_685_);
v___x_688_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_689_ = l_Lean_Expr_isConstOf(v___x_687_, v___x_688_);
if (v___x_689_ == 0)
{
uint8_t v___x_690_; 
lean_dec_ref(v___x_685_);
v___x_690_ = l_Lean_Expr_isApp(v___x_687_);
if (v___x_690_ == 0)
{
lean_dec_ref(v___x_687_);
return v___x_690_;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_691_ = l_Lean_Expr_appFnCleanup___redArg(v___x_687_);
v___x_692_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_693_ = l_Lean_Expr_isConstOf(v___x_691_, v___x_692_);
lean_dec_ref(v___x_691_);
if (v___x_693_ == 0)
{
lean_dec_ref(v___x_687_);
return v___x_693_;
}
else
{
lean_object* v_arg_694_; uint8_t v___x_695_; 
v_arg_694_ = lean_ctor_get(v___x_687_, 1);
lean_inc_ref(v_arg_694_);
lean_dec_ref(v___x_687_);
v___x_695_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_694_);
lean_dec_ref(v_arg_694_);
return v___x_695_;
}
}
}
else
{
lean_object* v_arg_696_; uint8_t v___x_697_; 
lean_dec_ref(v___x_687_);
v_arg_696_ = lean_ctor_get(v___x_685_, 1);
lean_inc_ref(v_arg_696_);
lean_dec_ref(v___x_685_);
v___x_697_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_696_);
lean_dec_ref(v_arg_696_);
return v___x_697_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___boxed(lean_object* v_e_698_){
_start:
{
uint8_t v_res_699_; lean_object* v_r_700_; 
v_res_699_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(v_e_698_);
lean_dec_ref(v_e_698_);
v_r_700_ = lean_box(v_res_699_);
return v_r_700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(lean_object* v_e_701_, lean_object* v_a_702_){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_701_, v_a_702_);
if (lean_ptr_tag(v___x_707_) == 0)
{
lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_781_; 
v_a_708_ = lean_ctor_get(v___x_707_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_781_ == 0)
{
v___x_710_ = v___x_707_;
v_isShared_711_ = v_isSharedCheck_781_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_dec(v___x_707_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_781_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; uint8_t v___x_713_; 
v___x_712_ = l_Lean_Expr_cleanupAnnotations(v_a_708_);
lean_dec(v_a_708_);
v___x_713_ = l_Lean_Expr_isApp(v___x_712_);
if (v___x_713_ == 0)
{
lean_dec_ref(v___x_712_);
lean_del_object(v___x_710_);
goto v___jp_704_;
}
else
{
lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_714_ = l_Lean_Expr_appFnCleanup___redArg(v___x_712_);
v___x_715_ = l_Lean_Expr_isApp(v___x_714_);
if (v___x_715_ == 0)
{
lean_dec_ref(v___x_714_);
lean_dec_ref(v___x_712_);
lean_del_object(v___x_710_);
goto v___jp_704_;
}
else
{
lean_object* v___x_716_; uint8_t v___x_717_; 
v___x_716_ = l_Lean_Expr_appFnCleanup___redArg(v___x_714_);
v___x_717_ = l_Lean_Expr_isApp(v___x_716_);
if (v___x_717_ == 0)
{
lean_dec_ref(v___x_716_);
lean_dec_ref(v___x_714_);
lean_dec_ref(v___x_712_);
lean_del_object(v___x_710_);
goto v___jp_704_;
}
else
{
lean_object* v_arg_718_; lean_object* v_arg_719_; lean_object* v_arg_720_; lean_object* v___x_721_; lean_object* v___x_722_; uint8_t v___x_723_; 
v_arg_718_ = lean_ctor_get(v___x_712_, 1);
lean_inc_ref(v_arg_718_);
lean_dec_ref(v___x_712_);
v_arg_719_ = lean_ctor_get(v___x_714_, 1);
lean_inc_ref(v_arg_719_);
lean_dec_ref(v___x_714_);
v_arg_720_ = lean_ctor_get(v___x_716_, 1);
lean_inc_ref(v_arg_720_);
v___x_721_ = l_Lean_Expr_appFnCleanup___redArg(v___x_716_);
lean_dec_ref(v___x_716_);
v___x_722_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_723_ = l_Lean_Expr_isConstOf(v___x_721_, v___x_722_);
if (v___x_723_ == 0)
{
uint8_t v___x_724_; 
v___x_724_ = l_Lean_Expr_isApp(v___x_721_);
if (v___x_724_ == 0)
{
lean_dec_ref(v___x_721_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
lean_del_object(v___x_710_);
goto v___jp_704_;
}
else
{
lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v___x_725_ = l_Lean_Expr_appFnCleanup___redArg(v___x_721_);
v___x_726_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_727_ = l_Lean_Expr_isConstOf(v___x_725_, v___x_726_);
lean_dec_ref(v___x_725_);
if (v___x_727_ == 0)
{
lean_dec_ref(v___x_721_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
lean_del_object(v___x_710_);
goto v___jp_704_;
}
else
{
lean_object* v_arg_728_; uint8_t v___x_729_; 
v_arg_728_ = lean_ctor_get(v___x_721_, 1);
lean_inc_ref(v_arg_728_);
lean_dec_ref(v___x_721_);
v___x_729_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_728_);
if (v___x_729_ == 0)
{
lean_object* v___x_730_; lean_object* v___x_732_; 
lean_dec_ref(v_arg_728_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
v___x_730_ = lean_box(0);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_730_);
v___x_732_ = v___x_710_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_730_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
else
{
lean_object* v___x_734_; uint8_t v___x_735_; uint8_t v_____do__lift_737_; 
v___x_734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_735_ = l_Lean_Expr_isConstOf(v_arg_728_, v___x_734_);
lean_dec_ref(v_arg_728_);
if (v___x_735_ == 0)
{
lean_object* v___x_747_; 
v___x_747_ = l_Lean_Meta_Structural_isInstLEInt___redArg(v_arg_720_, v_a_702_);
if (lean_ptr_tag(v___x_747_) == 0)
{
lean_object* v_a_748_; uint8_t v___x_749_; 
v_a_748_ = lean_ctor_get(v___x_747_, 0);
lean_inc(v_a_748_);
lean_dec_ref_known(v___x_747_, 1);
v___x_749_ = lean_unbox(v_a_748_);
lean_dec(v_a_748_);
v_____do__lift_737_ = v___x_749_;
goto v___jp_736_;
}
else
{
lean_object* v_a_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_757_; 
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
lean_del_object(v___x_710_);
v_a_750_ = lean_ctor_get(v___x_747_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v___x_747_);
if (v_isSharedCheck_757_ == 0)
{
v___x_752_ = v___x_747_;
v_isShared_753_ = v_isSharedCheck_757_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_a_750_);
lean_dec(v___x_747_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_757_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_755_; 
if (v_isShared_753_ == 0)
{
v___x_755_ = v___x_752_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_a_750_);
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
else
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_Meta_Structural_isInstLENat___redArg(v_arg_720_, v_a_702_);
if (lean_ptr_tag(v___x_758_) == 0)
{
lean_object* v_a_759_; uint8_t v___x_760_; 
v_a_759_ = lean_ctor_get(v___x_758_, 0);
lean_inc(v_a_759_);
lean_dec_ref_known(v___x_758_, 1);
v___x_760_ = lean_unbox(v_a_759_);
lean_dec(v_a_759_);
v_____do__lift_737_ = v___x_760_;
goto v___jp_736_;
}
else
{
lean_object* v_a_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_768_; 
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
lean_del_object(v___x_710_);
v_a_761_ = lean_ctor_get(v___x_758_, 0);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_758_);
if (v_isSharedCheck_768_ == 0)
{
v___x_763_ = v___x_758_;
v_isShared_764_ = v_isSharedCheck_768_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_a_761_);
lean_dec(v___x_758_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_768_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_766_; 
if (v_isShared_764_ == 0)
{
v___x_766_ = v___x_763_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_a_761_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
}
}
v___jp_736_:
{
if (v_____do__lift_737_ == 0)
{
lean_object* v___x_738_; lean_object* v___x_740_; 
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
v___x_738_ = lean_box(0);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_738_);
v___x_740_ = v___x_710_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_738_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
else
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_745_; 
v___x_742_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_742_, 0, v_arg_719_);
lean_ctor_set(v___x_742_, 1, v_arg_718_);
lean_ctor_set_uint8(v___x_742_, sizeof(void*)*2, v___x_723_);
lean_ctor_set_uint8(v___x_742_, sizeof(void*)*2 + 1, v___x_735_);
v___x_743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_743_);
v___x_745_ = v___x_710_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_743_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_769_; 
lean_dec_ref(v___x_721_);
v___x_769_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_720_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_772_; 
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_dec_ref(v_arg_718_);
v___x_770_ = lean_box(0);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_770_);
v___x_772_ = v___x_710_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_770_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
else
{
lean_object* v___x_774_; uint8_t v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_774_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_775_ = l_Lean_Expr_isConstOf(v_arg_720_, v___x_774_);
lean_dec_ref(v_arg_720_);
v___x_776_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_776_, 0, v_arg_719_);
lean_ctor_set(v___x_776_, 1, v_arg_718_);
lean_ctor_set_uint8(v___x_776_, sizeof(void*)*2, v___x_723_);
lean_ctor_set_uint8(v___x_776_, sizeof(void*)*2 + 1, v___x_775_);
v___x_777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_777_);
v___x_779_ = v___x_710_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v___x_777_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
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
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
v_a_782_ = lean_ctor_get(v___x_707_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_707_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v___x_707_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_787_; 
if (v_isShared_785_ == 0)
{
v___x_787_ = v___x_784_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_a_782_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
v___jp_704_:
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = lean_box(0);
v___x_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg___boxed(lean_object* v_e_790_, lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
lean_object* v_res_793_; 
v_res_793_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_790_, v_a_791_);
lean_dec(v_a_791_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(lean_object* v_e_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_794_, v_a_796_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___boxed(lean_object* v_e_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(v_e_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry_spec__0(lean_object* v_a_808_){
_start:
{
lean_object* v___x_809_; 
v___x_809_ = lean_nat_to_int(v_a_808_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(lean_object* v_p_810_, lean_object* v_atom_811_, lean_object* v_entries_812_){
_start:
{
lean_object* v_k_813_; lean_object* v___x_814_; lean_object* v_lin_815_; lean_object* v___y_817_; 
v_k_813_ = l_Int_Internal_Linear_Poly_getConst(v_p_810_);
v___x_814_ = lean_int_neg(v_k_813_);
v_lin_815_ = l_Int_Internal_Linear_Poly_addConst(v_p_810_, v___x_814_);
lean_dec(v___x_814_);
if (lean_ptr_tag(v_lin_815_) == 0)
{
lean_dec_ref_known(v_lin_815_, 1);
lean_dec(v_k_813_);
lean_dec_ref(v_atom_811_);
return v_entries_812_;
}
else
{
lean_object* v_ordered_821_; 
v_ordered_821_ = lean_ctor_get(v_entries_812_, 0);
if (!lean_is_scalar(v_ordered_821_))
{
lean_object* v_size_822_; 
v_size_822_ = lean_ctor_get(v_ordered_821_, 0);
lean_inc(v_size_822_);
v___y_817_ = v_size_822_;
goto v___jp_816_;
}
else
{
lean_object* v___x_823_; 
v___x_823_ = lean_unsigned_to_nat(0u);
v___y_817_ = v___x_823_;
goto v___jp_816_;
}
}
v___jp_816_:
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_818_ = lean_nat_to_int(v___y_817_);
v___x_819_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_819_, 0, v_lin_815_);
lean_ctor_set(v___x_819_, 1, v_k_813_);
lean_ctor_set(v___x_819_, 2, v_atom_811_);
v___x_820_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_entries_812_, v___x_818_, v___x_819_);
return v___x_820_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = lean_unsigned_to_nat(1u);
v___x_825_ = lean_nat_to_int(v___x_824_);
return v___x_825_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1(void){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_827_ = lean_int_neg(v___x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(lean_object* v_gen_839_, lean_object* v_c_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_){
_start:
{
lean_object* v___x_852_; 
v___x_852_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_c_840_, v_a_848_);
if (lean_ptr_tag(v___x_852_) == 0)
{
lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_964_; 
v_a_853_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_964_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_964_ == 0)
{
v___x_855_ = v___x_852_;
v_isShared_856_ = v_isSharedCheck_964_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_852_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_964_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
if (lean_obj_tag(v_a_853_) == 1)
{
lean_object* v_val_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_959_; 
lean_del_object(v___x_855_);
v_val_857_ = lean_ctor_get(v_a_853_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v_a_853_);
if (v_isSharedCheck_959_ == 0)
{
v___x_859_ = v_a_853_;
v_isShared_860_ = v_isSharedCheck_959_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_val_857_);
lean_dec(v_a_853_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_959_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v_a_861_; lean_object* v_b_862_; uint8_t v_isEq_863_; uint8_t v_isNat_864_; lean_object* v_fst_866_; lean_object* v_fst_867_; lean_object* v_snd_868_; lean_object* v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; 
v_a_861_ = lean_ctor_get(v_val_857_, 0);
lean_inc_ref(v_a_861_);
v_b_862_ = lean_ctor_get(v_val_857_, 1);
lean_inc_ref(v_b_862_);
v_isEq_863_ = lean_ctor_get_uint8(v_val_857_, sizeof(void*)*2);
v_isNat_864_ = lean_ctor_get_uint8(v_val_857_, sizeof(void*)*2 + 1);
lean_dec(v_val_857_);
if (v_isNat_864_ == 0)
{
lean_object* v___x_924_; 
lean_del_object(v___x_859_);
v___x_924_ = lean_box(0);
v_fst_866_ = v_a_861_;
v_fst_867_ = v_b_862_;
v_snd_868_ = v___x_924_;
v___y_869_ = v_a_841_;
v___y_870_ = v_a_842_;
v___y_871_ = v_a_843_;
v___y_872_ = v_a_844_;
v___y_873_ = v_a_845_;
v___y_874_ = v_a_846_;
v___y_875_ = v_a_847_;
v___y_876_ = v_a_848_;
v___y_877_ = v_a_849_;
v___y_878_ = v_a_850_;
goto v___jp_865_;
}
else
{
lean_object* v___x_925_; 
lean_inc_ref(v_a_861_);
v___x_925_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_a_861_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
if (lean_ptr_tag(v___x_925_) == 0)
{
lean_object* v_a_926_; lean_object* v_fst_927_; lean_object* v_snd_928_; lean_object* v___x_929_; 
v_a_926_ = lean_ctor_get(v___x_925_, 0);
lean_inc(v_a_926_);
lean_dec_ref_known(v___x_925_, 1);
v_fst_927_ = lean_ctor_get(v_a_926_, 0);
lean_inc(v_fst_927_);
v_snd_928_ = lean_ctor_get(v_a_926_, 1);
lean_inc(v_snd_928_);
lean_dec(v_a_926_);
lean_inc_ref(v_b_862_);
v___x_929_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_b_862_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
if (lean_ptr_tag(v___x_929_) == 0)
{
lean_object* v_a_930_; lean_object* v_fst_931_; lean_object* v_snd_932_; lean_object* v___y_934_; 
v_a_930_ = lean_ctor_get(v___x_929_, 0);
lean_inc(v_a_930_);
lean_dec_ref_known(v___x_929_, 1);
v_fst_931_ = lean_ctor_get(v_a_930_, 0);
lean_inc(v_fst_931_);
v_snd_932_ = lean_ctor_get(v_a_930_, 1);
lean_inc(v_snd_932_);
lean_dec(v_a_930_);
if (v_isEq_863_ == 0)
{
lean_object* v___x_941_; 
v___x_941_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4));
v___y_934_ = v___x_941_;
goto v___jp_933_;
}
else
{
lean_object* v___x_942_; 
v___x_942_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6));
v___y_934_ = v___x_942_;
goto v___jp_933_;
}
v___jp_933_:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_935_ = lean_box(0);
lean_inc(v___y_934_);
v___x_936_ = l_Lean_mkConst(v___y_934_, v___x_935_);
lean_inc(v_fst_931_);
lean_inc(v_fst_927_);
v___x_937_ = l_Lean_mkApp6(v___x_936_, v_a_861_, v_b_862_, v_fst_927_, v_fst_931_, v_snd_928_, v_snd_932_);
if (v_isShared_860_ == 0)
{
lean_ctor_set(v___x_859_, 0, v___x_937_);
v___x_939_ = v___x_859_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_937_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
v_fst_866_ = v_fst_927_;
v_fst_867_ = v_fst_931_;
v_snd_868_ = v___x_939_;
v___y_869_ = v_a_841_;
v___y_870_ = v_a_842_;
v___y_871_ = v_a_843_;
v___y_872_ = v_a_844_;
v___y_873_ = v_a_845_;
v___y_874_ = v_a_846_;
v___y_875_ = v_a_847_;
v___y_876_ = v_a_848_;
v___y_877_ = v_a_849_;
v___y_878_ = v_a_850_;
goto v___jp_865_;
}
}
}
else
{
lean_object* v_a_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_950_; 
lean_dec(v_snd_928_);
lean_dec(v_fst_927_);
lean_dec_ref(v_b_862_);
lean_dec_ref(v_a_861_);
lean_del_object(v___x_859_);
lean_dec(v_gen_839_);
v_a_943_ = lean_ctor_get(v___x_929_, 0);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_950_ == 0)
{
v___x_945_ = v___x_929_;
v_isShared_946_ = v_isSharedCheck_950_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_a_943_);
lean_dec(v___x_929_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_950_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_948_; 
if (v_isShared_946_ == 0)
{
v___x_948_ = v___x_945_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v_a_943_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
}
}
else
{
lean_object* v_a_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_958_; 
lean_dec_ref(v_b_862_);
lean_dec_ref(v_a_861_);
lean_del_object(v___x_859_);
lean_dec(v_gen_839_);
v_a_951_ = lean_ctor_get(v___x_925_, 0);
v_isSharedCheck_958_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_958_ == 0)
{
v___x_953_ = v___x_925_;
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_a_951_);
lean_dec(v___x_925_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_956_; 
if (v_isShared_954_ == 0)
{
v___x_956_ = v___x_953_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_a_951_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
v___jp_865_:
{
lean_object* v___x_879_; 
lean_inc(v_gen_839_);
v___x_879_ = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_866_, v_gen_839_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
if (lean_ptr_tag(v___x_879_) == 0)
{
lean_object* v_a_880_; lean_object* v___x_881_; 
v_a_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc(v_a_880_);
lean_dec_ref_known(v___x_879_, 1);
v___x_881_ = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_867_, v_gen_839_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
if (lean_ptr_tag(v___x_881_) == 0)
{
lean_object* v_a_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_907_; 
v_a_882_ = lean_ctor_get(v___x_881_, 0);
v_isSharedCheck_907_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_907_ == 0)
{
v___x_884_ = v___x_881_;
v_isShared_885_ = v_isSharedCheck_907_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_881_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_907_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
lean_inc(v_a_882_);
lean_inc(v_a_880_);
v___x_886_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_886_, 0, v_a_880_);
lean_ctor_set(v___x_886_, 1, v_a_882_);
v___x_887_ = l_Int_Internal_Linear_Expr_norm(v___x_886_);
lean_dec_ref_known(v___x_886_, 2);
if (v_isEq_863_ == 0)
{
uint8_t v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_888_ = 0;
v___x_889_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_889_, 0, v_snd_868_);
lean_ctor_set(v___x_889_, 1, v_a_880_);
lean_ctor_set(v___x_889_, 2, v_a_882_);
lean_ctor_set_uint8(v___x_889_, sizeof(void*)*3, v___x_888_);
v___x_890_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_891_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_887_, v___x_889_, v___x_890_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_891_);
v___x_893_ = v___x_884_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v___x_891_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
return v___x_893_;
}
}
else
{
lean_object* v___x_895_; lean_object* v___x_896_; uint8_t v___x_897_; lean_object* v___x_898_; uint8_t v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_905_; 
v___x_895_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
lean_inc_ref(v___x_887_);
v___x_896_ = l_Int_Internal_Linear_Poly_mul(v___x_887_, v___x_895_);
v___x_897_ = 2;
lean_inc(v_a_882_);
lean_inc(v_a_880_);
lean_inc(v_snd_868_);
v___x_898_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_898_, 0, v_snd_868_);
lean_ctor_set(v___x_898_, 1, v_a_880_);
lean_ctor_set(v___x_898_, 2, v_a_882_);
lean_ctor_set_uint8(v___x_898_, sizeof(void*)*3, v___x_897_);
v___x_899_ = 1;
v___x_900_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_900_, 0, v_snd_868_);
lean_ctor_set(v___x_900_, 1, v_a_880_);
lean_ctor_set(v___x_900_, 2, v_a_882_);
lean_ctor_set_uint8(v___x_900_, sizeof(void*)*3, v___x_899_);
v___x_901_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_902_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_887_, v___x_900_, v___x_901_);
v___x_903_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_896_, v___x_898_, v___x_902_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_903_);
v___x_905_ = v___x_884_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v___x_903_);
v___x_905_ = v_reuseFailAlloc_906_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
return v___x_905_;
}
}
}
}
else
{
lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_915_; 
lean_dec(v_a_880_);
lean_dec(v_snd_868_);
v_a_908_ = lean_ctor_get(v___x_881_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_881_);
if (v_isSharedCheck_915_ == 0)
{
v___x_910_ = v___x_881_;
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_dec(v___x_881_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_908_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
else
{
lean_object* v_a_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_923_; 
lean_dec(v_snd_868_);
lean_dec_ref(v_fst_867_);
lean_dec(v_gen_839_);
v_a_916_ = lean_ctor_get(v___x_879_, 0);
v_isSharedCheck_923_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_923_ == 0)
{
v___x_918_ = v___x_879_;
v_isShared_919_ = v_isSharedCheck_923_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_a_916_);
lean_dec(v___x_879_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_923_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_921_; 
if (v_isShared_919_ == 0)
{
v___x_921_ = v___x_918_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_a_916_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
}
}
}
}
else
{
lean_object* v___x_960_; lean_object* v___x_962_; 
lean_dec(v_a_853_);
lean_dec(v_gen_839_);
v___x_960_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
if (v_isShared_856_ == 0)
{
lean_ctor_set(v___x_855_, 0, v___x_960_);
v___x_962_ = v___x_855_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v___x_960_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
return v___x_962_;
}
}
}
}
else
{
lean_object* v_a_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_972_; 
lean_dec(v_gen_839_);
v_a_965_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_972_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_972_ == 0)
{
v___x_967_ = v___x_852_;
v_isShared_968_ = v_isSharedCheck_972_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_a_965_);
lean_dec(v___x_852_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_972_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_970_; 
if (v_isShared_968_ == 0)
{
v___x_970_ = v___x_967_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_a_965_);
v___x_970_ = v_reuseFailAlloc_971_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
return v___x_970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___boxed(lean_object* v_gen_973_, lean_object* v_c_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_gen_973_, v_c_974_, v_a_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
lean_dec(v_a_978_);
lean_dec_ref(v_a_977_);
lean_dec(v_a_976_);
lean_dec(v_a_975_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(lean_object* v_b_987_, lean_object* v_k_988_, lean_object* v_t_989_){
_start:
{
if (!lean_is_scalar(v_t_989_))
{
lean_object* v_size_990_; lean_object* v_k_991_; lean_object* v_v_992_; lean_object* v_l_993_; lean_object* v_r_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1017_; 
v_size_990_ = lean_ctor_get(v_t_989_, 0);
v_k_991_ = lean_ctor_get(v_t_989_, 1);
v_v_992_ = lean_ctor_get(v_t_989_, 2);
v_l_993_ = lean_ctor_get(v_t_989_, 3);
v_r_994_ = lean_ctor_get(v_t_989_, 4);
v_isSharedCheck_1017_ = !lean_is_exclusive(v_t_989_);
if (v_isSharedCheck_1017_ == 0)
{
v___x_996_ = v_t_989_;
v_isShared_997_ = v_isSharedCheck_1017_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_r_994_);
lean_inc(v_l_993_);
lean_inc(v_v_992_);
lean_inc(v_k_991_);
lean_inc(v_size_990_);
lean_dec(v_t_989_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1017_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
uint8_t v___x_998_; 
v___x_998_ = lean_int_dec_lt(v_k_988_, v_k_991_);
if (v___x_998_ == 0)
{
uint8_t v___x_999_; 
v___x_999_ = lean_int_dec_eq(v_k_988_, v_k_991_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_1000_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_987_, v_k_988_, v_r_994_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 4, v___x_1000_);
v___x_1002_ = v___x_996_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_size_990_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_k_991_);
lean_ctor_set(v_reuseFailAlloc_1003_, 2, v_v_992_);
lean_ctor_set(v_reuseFailAlloc_1003_, 3, v_l_993_);
lean_ctor_set(v_reuseFailAlloc_1003_, 4, v___x_1000_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
else
{
lean_object* v_k_1004_; lean_object* v_k_1005_; uint8_t v___x_1006_; 
lean_dec(v_k_991_);
v_k_1004_ = lean_ctor_get(v_v_992_, 1);
v_k_1005_ = lean_ctor_get(v_b_987_, 1);
v___x_1006_ = lean_int_dec_lt(v_k_1004_, v_k_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1008_; 
lean_dec_ref(v_b_987_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 1, v_k_988_);
v___x_1008_ = v___x_996_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_size_990_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_k_988_);
lean_ctor_set(v_reuseFailAlloc_1009_, 2, v_v_992_);
lean_ctor_set(v_reuseFailAlloc_1009_, 3, v_l_993_);
lean_ctor_set(v_reuseFailAlloc_1009_, 4, v_r_994_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
}
}
else
{
lean_object* v___x_1011_; 
lean_dec(v_v_992_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 2, v_b_987_);
lean_ctor_set(v___x_996_, 1, v_k_988_);
v___x_1011_ = v___x_996_;
goto v_reusejp_1010_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_size_990_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v_k_988_);
lean_ctor_set(v_reuseFailAlloc_1012_, 2, v_b_987_);
lean_ctor_set(v_reuseFailAlloc_1012_, 3, v_l_993_);
lean_ctor_set(v_reuseFailAlloc_1012_, 4, v_r_994_);
v___x_1011_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1010_;
}
v_reusejp_1010_:
{
return v___x_1011_;
}
}
}
}
else
{
lean_object* v___x_1013_; lean_object* v___x_1015_; 
v___x_1013_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_987_, v_k_988_, v_l_993_);
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 3, v___x_1013_);
v___x_1015_ = v___x_996_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_size_990_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v_k_991_);
lean_ctor_set(v_reuseFailAlloc_1016_, 2, v_v_992_);
lean_ctor_set(v_reuseFailAlloc_1016_, 3, v___x_1013_);
lean_ctor_set(v_reuseFailAlloc_1016_, 4, v_r_994_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
return v___x_1015_;
}
}
}
}
else
{
lean_dec(v_k_988_);
lean_dec_ref(v_b_987_);
return v_t_989_;
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = lean_unsigned_to_nat(0u);
v___x_1019_ = lean_nat_to_int(v___x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(lean_object* v_init_1020_, lean_object* v_x_1021_){
_start:
{
if (!lean_is_scalar(v_x_1021_))
{
lean_object* v_v_1022_; lean_object* v_l_1023_; lean_object* v_r_1024_; lean_object* v___x_1025_; lean_object* v_ordered_1026_; lean_object* v_index_1027_; lean_object* v_lin_1028_; lean_object* v___x_1029_; 
v_v_1022_ = lean_ctor_get(v_x_1021_, 2);
lean_inc(v_v_1022_);
v_l_1023_ = lean_ctor_get(v_x_1021_, 3);
lean_inc(v_l_1023_);
v_r_1024_ = lean_ctor_get(v_x_1021_, 4);
lean_inc(v_r_1024_);
lean_dec_ref_known(v_x_1021_, 5);
v___x_1025_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1020_, v_l_1023_);
v_ordered_1026_ = lean_ctor_get(v___x_1025_, 0);
v_index_1027_ = lean_ctor_get(v___x_1025_, 1);
v_lin_1028_ = lean_ctor_get(v_v_1022_, 0);
v___x_1029_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_1027_, v_lin_1028_);
if (lean_obj_tag(v___x_1029_) == 1)
{
lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1039_; 
lean_inc_ref(v_index_1027_);
lean_inc(v_ordered_1026_);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_1025_);
if (v_isSharedCheck_1039_ == 0)
{
lean_object* v_unused_1040_; lean_object* v_unused_1041_; 
v_unused_1040_ = lean_ctor_get(v___x_1025_, 1);
lean_dec(v_unused_1040_);
v_unused_1041_ = lean_ctor_get(v___x_1025_, 0);
lean_dec(v_unused_1041_);
v___x_1031_ = v___x_1025_;
v_isShared_1032_ = v_isSharedCheck_1039_;
goto v_resetjp_1030_;
}
else
{
lean_dec(v___x_1025_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1039_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v_val_1033_; lean_object* v___x_1034_; lean_object* v___x_1036_; 
v_val_1033_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_val_1033_);
lean_dec_ref_known(v___x_1029_, 1);
v___x_1034_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_v_1022_, v_val_1033_, v_ordered_1026_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 0, v___x_1034_);
v___x_1036_ = v___x_1031_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_index_1027_);
v___x_1036_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
v_init_1020_ = v___x_1036_;
v_x_1021_ = v_r_1024_;
goto _start;
}
}
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
lean_dec(v___x_1029_);
v___x_1042_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1043_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_ordered_1026_, v___x_1042_);
v___x_1044_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_1045_ = lean_int_add(v___x_1043_, v___x_1044_);
lean_dec(v___x_1043_);
v___x_1046_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1025_, v___x_1045_, v_v_1022_);
v_init_1020_ = v___x_1046_;
v_x_1021_ = v_r_1024_;
goto _start;
}
}
else
{
return v_init_1020_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(lean_object* v_k_1048_, lean_object* v_t_1049_){
_start:
{
if (!lean_is_scalar(v_t_1049_))
{
lean_object* v_k_1050_; lean_object* v_v_1051_; lean_object* v_l_1052_; lean_object* v_r_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1708_; 
v_k_1050_ = lean_ctor_get(v_t_1049_, 1);
v_v_1051_ = lean_ctor_get(v_t_1049_, 2);
v_l_1052_ = lean_ctor_get(v_t_1049_, 3);
v_r_1053_ = lean_ctor_get(v_t_1049_, 4);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_t_1049_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; 
v_unused_1709_ = lean_ctor_get(v_t_1049_, 0);
lean_dec(v_unused_1709_);
v___x_1055_ = v_t_1049_;
v_isShared_1056_ = v_isSharedCheck_1708_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_r_1053_);
lean_inc(v_l_1052_);
lean_inc(v_v_1051_);
lean_inc(v_k_1050_);
lean_dec(v_t_1049_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1708_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
uint8_t v___x_1057_; 
v___x_1057_ = lean_int_dec_lt(v_k_1048_, v_k_1050_);
if (v___x_1057_ == 0)
{
uint8_t v___x_1058_; 
v___x_1058_ = lean_int_dec_eq(v_k_1048_, v_k_1050_);
if (v___x_1058_ == 0)
{
lean_object* v_impl_1059_; lean_object* v___x_1060_; 
v_impl_1059_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1048_, v_r_1053_);
v___x_1060_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1059_))
{
if (!lean_is_scalar(v_l_1052_))
{
lean_object* v_size_1061_; lean_object* v_size_1062_; lean_object* v_k_1063_; lean_object* v_v_1064_; lean_object* v_l_1065_; lean_object* v_r_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; uint8_t v___x_1069_; 
v_size_1061_ = lean_ctor_get(v_impl_1059_, 0);
v_size_1062_ = lean_ctor_get(v_l_1052_, 0);
v_k_1063_ = lean_ctor_get(v_l_1052_, 1);
v_v_1064_ = lean_ctor_get(v_l_1052_, 2);
v_l_1065_ = lean_ctor_get(v_l_1052_, 3);
v_r_1066_ = lean_ctor_get(v_l_1052_, 4);
lean_inc(v_r_1066_);
v___x_1067_ = lean_unsigned_to_nat(3u);
v___x_1068_ = lean_nat_mul(v___x_1067_, v_size_1061_);
v___x_1069_ = lean_nat_dec_lt(v___x_1068_, v_size_1062_);
lean_dec(v___x_1068_);
if (v___x_1069_ == 0)
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1073_; 
lean_dec(v_r_1066_);
v___x_1070_ = lean_nat_add(v___x_1060_, v_size_1062_);
v___x_1071_ = lean_nat_add(v___x_1070_, v_size_1061_);
lean_dec(v___x_1070_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_impl_1059_);
lean_ctor_set(v___x_1055_, 0, v___x_1071_);
v___x_1073_ = v___x_1055_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___x_1071_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1074_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1074_, 3, v_l_1052_);
lean_ctor_set(v_reuseFailAlloc_1074_, 4, v_impl_1059_);
v___x_1073_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
return v___x_1073_;
}
}
else
{
lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1140_; 
lean_inc(v_l_1065_);
lean_inc(v_v_1064_);
lean_inc(v_k_1063_);
lean_inc(v_size_1062_);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1140_ == 0)
{
lean_object* v_unused_1141_; lean_object* v_unused_1142_; lean_object* v_unused_1143_; lean_object* v_unused_1144_; lean_object* v_unused_1145_; 
v_unused_1141_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1141_);
v_unused_1142_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1142_);
v_unused_1143_ = lean_ctor_get(v_l_1052_, 2);
lean_dec(v_unused_1143_);
v_unused_1144_ = lean_ctor_get(v_l_1052_, 1);
lean_dec(v_unused_1144_);
v_unused_1145_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1145_);
v___x_1076_ = v_l_1052_;
v_isShared_1077_ = v_isSharedCheck_1140_;
goto v_resetjp_1075_;
}
else
{
lean_dec(v_l_1052_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1140_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v_size_1078_; lean_object* v_size_1079_; lean_object* v_k_1080_; lean_object* v_v_1081_; lean_object* v_l_1082_; lean_object* v_r_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; uint8_t v___x_1086_; 
v_size_1078_ = lean_ctor_get(v_l_1065_, 0);
v_size_1079_ = lean_ctor_get(v_r_1066_, 0);
v_k_1080_ = lean_ctor_get(v_r_1066_, 1);
v_v_1081_ = lean_ctor_get(v_r_1066_, 2);
v_l_1082_ = lean_ctor_get(v_r_1066_, 3);
v_r_1083_ = lean_ctor_get(v_r_1066_, 4);
v___x_1084_ = lean_unsigned_to_nat(2u);
v___x_1085_ = lean_nat_mul(v___x_1084_, v_size_1078_);
v___x_1086_ = lean_nat_dec_lt(v_size_1079_, v___x_1085_);
lean_dec(v___x_1085_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1088_; uint8_t v_isShared_1089_; uint8_t v_isSharedCheck_1115_; 
lean_inc(v_r_1083_);
lean_inc(v_l_1082_);
lean_inc(v_v_1081_);
lean_inc(v_k_1080_);
v_isSharedCheck_1115_ = !lean_is_exclusive(v_r_1066_);
if (v_isSharedCheck_1115_ == 0)
{
lean_object* v_unused_1116_; lean_object* v_unused_1117_; lean_object* v_unused_1118_; lean_object* v_unused_1119_; lean_object* v_unused_1120_; 
v_unused_1116_ = lean_ctor_get(v_r_1066_, 4);
lean_dec(v_unused_1116_);
v_unused_1117_ = lean_ctor_get(v_r_1066_, 3);
lean_dec(v_unused_1117_);
v_unused_1118_ = lean_ctor_get(v_r_1066_, 2);
lean_dec(v_unused_1118_);
v_unused_1119_ = lean_ctor_get(v_r_1066_, 1);
lean_dec(v_unused_1119_);
v_unused_1120_ = lean_ctor_get(v_r_1066_, 0);
lean_dec(v_unused_1120_);
v___x_1088_ = v_r_1066_;
v_isShared_1089_ = v_isSharedCheck_1115_;
goto v_resetjp_1087_;
}
else
{
lean_dec(v_r_1066_);
v___x_1088_ = lean_box(0);
v_isShared_1089_ = v_isSharedCheck_1115_;
goto v_resetjp_1087_;
}
v_resetjp_1087_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___x_1103_; lean_object* v___y_1105_; 
v___x_1090_ = lean_nat_add(v___x_1060_, v_size_1062_);
lean_dec(v_size_1062_);
v___x_1091_ = lean_nat_add(v___x_1090_, v_size_1061_);
lean_dec(v___x_1090_);
v___x_1103_ = lean_nat_add(v___x_1060_, v_size_1078_);
if (!lean_is_scalar(v_l_1082_))
{
lean_object* v_size_1113_; 
v_size_1113_ = lean_ctor_get(v_l_1082_, 0);
lean_inc(v_size_1113_);
v___y_1105_ = v_size_1113_;
goto v___jp_1104_;
}
else
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_unsigned_to_nat(0u);
v___y_1105_ = v___x_1114_;
goto v___jp_1104_;
}
v___jp_1092_:
{
lean_object* v___x_1096_; lean_object* v___x_1098_; 
v___x_1096_ = lean_nat_add(v___y_1094_, v___y_1095_);
lean_dec(v___y_1095_);
lean_dec(v___y_1094_);
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 4, v_impl_1059_);
lean_ctor_set(v___x_1088_, 3, v_r_1083_);
lean_ctor_set(v___x_1088_, 2, v_v_1051_);
lean_ctor_set(v___x_1088_, 1, v_k_1050_);
lean_ctor_set(v___x_1088_, 0, v___x_1096_);
v___x_1098_ = v___x_1088_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1096_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1102_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1102_, 3, v_r_1083_);
lean_ctor_set(v_reuseFailAlloc_1102_, 4, v_impl_1059_);
v___x_1098_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_object* v___x_1100_; 
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 4, v___x_1098_);
lean_ctor_set(v___x_1076_, 3, v___y_1093_);
lean_ctor_set(v___x_1076_, 2, v_v_1081_);
lean_ctor_set(v___x_1076_, 1, v_k_1080_);
lean_ctor_set(v___x_1076_, 0, v___x_1091_);
v___x_1100_ = v___x_1076_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v___x_1091_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_k_1080_);
lean_ctor_set(v_reuseFailAlloc_1101_, 2, v_v_1081_);
lean_ctor_set(v_reuseFailAlloc_1101_, 3, v___y_1093_);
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
v___jp_1104_:
{
lean_object* v___x_1106_; lean_object* v___x_1108_; 
v___x_1106_ = lean_nat_add(v___x_1103_, v___y_1105_);
lean_dec(v___y_1105_);
lean_dec(v___x_1103_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_l_1082_);
lean_ctor_set(v___x_1055_, 3, v_l_1065_);
lean_ctor_set(v___x_1055_, 2, v_v_1064_);
lean_ctor_set(v___x_1055_, 1, v_k_1063_);
lean_ctor_set(v___x_1055_, 0, v___x_1106_);
v___x_1108_ = v___x_1055_;
goto v_reusejp_1107_;
}
else
{
lean_object* v_reuseFailAlloc_1112_; 
v_reuseFailAlloc_1112_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1112_, 0, v___x_1106_);
lean_ctor_set(v_reuseFailAlloc_1112_, 1, v_k_1063_);
lean_ctor_set(v_reuseFailAlloc_1112_, 2, v_v_1064_);
lean_ctor_set(v_reuseFailAlloc_1112_, 3, v_l_1065_);
lean_ctor_set(v_reuseFailAlloc_1112_, 4, v_l_1082_);
v___x_1108_ = v_reuseFailAlloc_1112_;
goto v_reusejp_1107_;
}
v_reusejp_1107_:
{
lean_object* v___x_1109_; 
v___x_1109_ = lean_nat_add(v___x_1060_, v_size_1061_);
if (!lean_is_scalar(v_r_1083_))
{
lean_object* v_size_1110_; 
v_size_1110_ = lean_ctor_get(v_r_1083_, 0);
lean_inc(v_size_1110_);
v___y_1093_ = v___x_1108_;
v___y_1094_ = v___x_1109_;
v___y_1095_ = v_size_1110_;
goto v___jp_1092_;
}
else
{
lean_object* v___x_1111_; 
v___x_1111_ = lean_unsigned_to_nat(0u);
v___y_1093_ = v___x_1108_;
v___y_1094_ = v___x_1109_;
v___y_1095_ = v___x_1111_;
goto v___jp_1092_;
}
}
}
}
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
lean_del_object(v___x_1055_);
v___x_1121_ = lean_nat_add(v___x_1060_, v_size_1062_);
lean_dec(v_size_1062_);
v___x_1122_ = lean_nat_add(v___x_1121_, v_size_1061_);
lean_dec(v___x_1121_);
v___x_1123_ = lean_nat_add(v___x_1060_, v_size_1061_);
v___x_1124_ = lean_nat_add(v___x_1123_, v_size_1079_);
lean_dec(v___x_1123_);
lean_inc_ref(v_impl_1059_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 4, v_impl_1059_);
lean_ctor_set(v___x_1076_, 3, v_r_1066_);
lean_ctor_set(v___x_1076_, 2, v_v_1051_);
lean_ctor_set(v___x_1076_, 1, v_k_1050_);
lean_ctor_set(v___x_1076_, 0, v___x_1124_);
v___x_1126_ = v___x_1076_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1124_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1139_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1139_, 3, v_r_1066_);
lean_ctor_set(v_reuseFailAlloc_1139_, 4, v_impl_1059_);
v___x_1126_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1133_; 
v_isSharedCheck_1133_ = !lean_is_exclusive(v_impl_1059_);
if (v_isSharedCheck_1133_ == 0)
{
lean_object* v_unused_1134_; lean_object* v_unused_1135_; lean_object* v_unused_1136_; lean_object* v_unused_1137_; lean_object* v_unused_1138_; 
v_unused_1134_ = lean_ctor_get(v_impl_1059_, 4);
lean_dec(v_unused_1134_);
v_unused_1135_ = lean_ctor_get(v_impl_1059_, 3);
lean_dec(v_unused_1135_);
v_unused_1136_ = lean_ctor_get(v_impl_1059_, 2);
lean_dec(v_unused_1136_);
v_unused_1137_ = lean_ctor_get(v_impl_1059_, 1);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_impl_1059_, 0);
lean_dec(v_unused_1138_);
v___x_1128_ = v_impl_1059_;
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
else
{
lean_dec(v_impl_1059_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 4, v___x_1126_);
lean_ctor_set(v___x_1128_, 3, v_l_1065_);
lean_ctor_set(v___x_1128_, 2, v_v_1064_);
lean_ctor_set(v___x_1128_, 1, v_k_1063_);
lean_ctor_set(v___x_1128_, 0, v___x_1122_);
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1122_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v_k_1063_);
lean_ctor_set(v_reuseFailAlloc_1132_, 2, v_v_1064_);
lean_ctor_set(v_reuseFailAlloc_1132_, 3, v_l_1065_);
lean_ctor_set(v_reuseFailAlloc_1132_, 4, v___x_1126_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v_size_1146_ = lean_ctor_get(v_impl_1059_, 0);
v___x_1147_ = lean_nat_add(v___x_1060_, v_size_1146_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_impl_1059_);
lean_ctor_set(v___x_1055_, 0, v___x_1147_);
v___x_1149_ = v___x_1055_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v___x_1147_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1150_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1150_, 3, v_l_1052_);
lean_ctor_set(v_reuseFailAlloc_1150_, 4, v_impl_1059_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1052_))
{
lean_object* v_l_1151_; 
v_l_1151_ = lean_ctor_get(v_l_1052_, 3);
if (!lean_is_scalar(v_l_1151_))
{
lean_object* v_r_1152_; 
lean_inc_ref(v_l_1151_);
v_r_1152_ = lean_ctor_get(v_l_1052_, 4);
lean_inc(v_r_1152_);
if (!lean_is_scalar(v_r_1152_))
{
lean_object* v_size_1153_; lean_object* v_k_1154_; lean_object* v_v_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1168_; 
v_size_1153_ = lean_ctor_get(v_l_1052_, 0);
v_k_1154_ = lean_ctor_get(v_l_1052_, 1);
v_v_1155_ = lean_ctor_get(v_l_1052_, 2);
v_isSharedCheck_1168_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1168_ == 0)
{
lean_object* v_unused_1169_; lean_object* v_unused_1170_; 
v_unused_1169_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1169_);
v_unused_1170_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1170_);
v___x_1157_ = v_l_1052_;
v_isShared_1158_ = v_isSharedCheck_1168_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_v_1155_);
lean_inc(v_k_1154_);
lean_inc(v_size_1153_);
lean_dec(v_l_1052_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1168_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_size_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1163_; 
v_size_1159_ = lean_ctor_get(v_r_1152_, 0);
v___x_1160_ = lean_nat_add(v___x_1060_, v_size_1153_);
lean_dec(v_size_1153_);
v___x_1161_ = lean_nat_add(v___x_1060_, v_size_1159_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 4, v_impl_1059_);
lean_ctor_set(v___x_1157_, 3, v_r_1152_);
lean_ctor_set(v___x_1157_, 2, v_v_1051_);
lean_ctor_set(v___x_1157_, 1, v_k_1050_);
lean_ctor_set(v___x_1157_, 0, v___x_1161_);
v___x_1163_ = v___x_1157_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1167_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1167_, 3, v_r_1152_);
lean_ctor_set(v_reuseFailAlloc_1167_, 4, v_impl_1059_);
v___x_1163_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1165_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v___x_1163_);
lean_ctor_set(v___x_1055_, 3, v_l_1151_);
lean_ctor_set(v___x_1055_, 2, v_v_1155_);
lean_ctor_set(v___x_1055_, 1, v_k_1154_);
lean_ctor_set(v___x_1055_, 0, v___x_1160_);
v___x_1165_ = v___x_1055_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1160_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_k_1154_);
lean_ctor_set(v_reuseFailAlloc_1166_, 2, v_v_1155_);
lean_ctor_set(v_reuseFailAlloc_1166_, 3, v_l_1151_);
lean_ctor_set(v_reuseFailAlloc_1166_, 4, v___x_1163_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
}
}
else
{
lean_object* v_k_1171_; lean_object* v_v_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1183_; 
v_k_1171_ = lean_ctor_get(v_l_1052_, 1);
v_v_1172_ = lean_ctor_get(v_l_1052_, 2);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1183_ == 0)
{
lean_object* v_unused_1184_; lean_object* v_unused_1185_; lean_object* v_unused_1186_; 
v_unused_1184_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1184_);
v_unused_1185_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1185_);
v_unused_1186_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1186_);
v___x_1174_ = v_l_1052_;
v_isShared_1175_ = v_isSharedCheck_1183_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_v_1172_);
lean_inc(v_k_1171_);
lean_dec(v_l_1052_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1183_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1176_; lean_object* v___x_1178_; 
v___x_1176_ = lean_unsigned_to_nat(3u);
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 3, v_r_1152_);
lean_ctor_set(v___x_1174_, 2, v_v_1051_);
lean_ctor_set(v___x_1174_, 1, v_k_1050_);
lean_ctor_set(v___x_1174_, 0, v___x_1060_);
v___x_1178_ = v___x_1174_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v___x_1060_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1182_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1182_, 3, v_r_1152_);
lean_ctor_set(v_reuseFailAlloc_1182_, 4, v_r_1152_);
v___x_1178_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
lean_object* v___x_1180_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v___x_1178_);
lean_ctor_set(v___x_1055_, 3, v_l_1151_);
lean_ctor_set(v___x_1055_, 2, v_v_1172_);
lean_ctor_set(v___x_1055_, 1, v_k_1171_);
lean_ctor_set(v___x_1055_, 0, v___x_1176_);
v___x_1180_ = v___x_1055_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1176_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v_k_1171_);
lean_ctor_set(v_reuseFailAlloc_1181_, 2, v_v_1172_);
lean_ctor_set(v_reuseFailAlloc_1181_, 3, v_l_1151_);
lean_ctor_set(v_reuseFailAlloc_1181_, 4, v___x_1178_);
v___x_1180_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
return v___x_1180_;
}
}
}
}
}
else
{
lean_object* v_r_1187_; 
v_r_1187_ = lean_ctor_get(v_l_1052_, 4);
lean_inc(v_r_1187_);
if (!lean_is_scalar(v_r_1187_))
{
lean_object* v_k_1188_; lean_object* v_v_1189_; lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1212_; 
lean_inc(v_l_1151_);
v_k_1188_ = lean_ctor_get(v_l_1052_, 1);
v_v_1189_ = lean_ctor_get(v_l_1052_, 2);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1212_ == 0)
{
lean_object* v_unused_1213_; lean_object* v_unused_1214_; lean_object* v_unused_1215_; 
v_unused_1213_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1213_);
v_unused_1214_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1214_);
v_unused_1215_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1215_);
v___x_1191_ = v_l_1052_;
v_isShared_1192_ = v_isSharedCheck_1212_;
goto v_resetjp_1190_;
}
else
{
lean_inc(v_v_1189_);
lean_inc(v_k_1188_);
lean_dec(v_l_1052_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1212_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v_k_1193_; lean_object* v_v_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1208_; 
v_k_1193_ = lean_ctor_get(v_r_1187_, 1);
v_v_1194_ = lean_ctor_get(v_r_1187_, 2);
v_isSharedCheck_1208_ = !lean_is_exclusive(v_r_1187_);
if (v_isSharedCheck_1208_ == 0)
{
lean_object* v_unused_1209_; lean_object* v_unused_1210_; lean_object* v_unused_1211_; 
v_unused_1209_ = lean_ctor_get(v_r_1187_, 4);
lean_dec(v_unused_1209_);
v_unused_1210_ = lean_ctor_get(v_r_1187_, 3);
lean_dec(v_unused_1210_);
v_unused_1211_ = lean_ctor_get(v_r_1187_, 0);
lean_dec(v_unused_1211_);
v___x_1196_ = v_r_1187_;
v_isShared_1197_ = v_isSharedCheck_1208_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_v_1194_);
lean_inc(v_k_1193_);
lean_dec(v_r_1187_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1208_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1198_ = lean_unsigned_to_nat(3u);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 4, v_l_1151_);
lean_ctor_set(v___x_1196_, 3, v_l_1151_);
lean_ctor_set(v___x_1196_, 2, v_v_1189_);
lean_ctor_set(v___x_1196_, 1, v_k_1188_);
lean_ctor_set(v___x_1196_, 0, v___x_1060_);
v___x_1200_ = v___x_1196_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v___x_1060_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_k_1188_);
lean_ctor_set(v_reuseFailAlloc_1207_, 2, v_v_1189_);
lean_ctor_set(v_reuseFailAlloc_1207_, 3, v_l_1151_);
lean_ctor_set(v_reuseFailAlloc_1207_, 4, v_l_1151_);
v___x_1200_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1202_; 
if (v_isShared_1192_ == 0)
{
lean_ctor_set(v___x_1191_, 4, v_l_1151_);
lean_ctor_set(v___x_1191_, 2, v_v_1051_);
lean_ctor_set(v___x_1191_, 1, v_k_1050_);
lean_ctor_set(v___x_1191_, 0, v___x_1060_);
v___x_1202_ = v___x_1191_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v___x_1060_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1206_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1206_, 3, v_l_1151_);
lean_ctor_set(v_reuseFailAlloc_1206_, 4, v_l_1151_);
v___x_1202_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1204_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v___x_1202_);
lean_ctor_set(v___x_1055_, 3, v___x_1200_);
lean_ctor_set(v___x_1055_, 2, v_v_1194_);
lean_ctor_set(v___x_1055_, 1, v_k_1193_);
lean_ctor_set(v___x_1055_, 0, v___x_1198_);
v___x_1204_ = v___x_1055_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v___x_1198_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v_k_1193_);
lean_ctor_set(v_reuseFailAlloc_1205_, 2, v_v_1194_);
lean_ctor_set(v_reuseFailAlloc_1205_, 3, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1205_, 4, v___x_1202_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
return v___x_1204_;
}
}
}
}
}
}
else
{
lean_object* v___x_1216_; lean_object* v___x_1218_; 
v___x_1216_ = lean_unsigned_to_nat(2u);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_r_1187_);
lean_ctor_set(v___x_1055_, 0, v___x_1216_);
v___x_1218_ = v___x_1055_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1219_, 3, v_l_1052_);
lean_ctor_set(v_reuseFailAlloc_1219_, 4, v_r_1187_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
return v___x_1218_;
}
}
}
}
else
{
lean_object* v___x_1221_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_l_1052_);
lean_ctor_set(v___x_1055_, 0, v___x_1060_);
v___x_1221_ = v___x_1055_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1060_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v_l_1052_);
lean_ctor_set(v_reuseFailAlloc_1222_, 4, v_l_1052_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
}
else
{
lean_del_object(v___x_1055_);
lean_dec(v_v_1051_);
lean_dec(v_k_1050_);
if (!lean_is_scalar(v_l_1052_))
{
if (!lean_is_scalar(v_r_1053_))
{
lean_object* v_size_1223_; lean_object* v_k_1224_; lean_object* v_v_1225_; lean_object* v_l_1226_; lean_object* v_r_1227_; lean_object* v_size_1228_; lean_object* v_k_1229_; lean_object* v_v_1230_; lean_object* v_l_1231_; lean_object* v_r_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; 
v_size_1223_ = lean_ctor_get(v_l_1052_, 0);
v_k_1224_ = lean_ctor_get(v_l_1052_, 1);
v_v_1225_ = lean_ctor_get(v_l_1052_, 2);
v_l_1226_ = lean_ctor_get(v_l_1052_, 3);
v_r_1227_ = lean_ctor_get(v_l_1052_, 4);
lean_inc(v_r_1227_);
v_size_1228_ = lean_ctor_get(v_r_1053_, 0);
v_k_1229_ = lean_ctor_get(v_r_1053_, 1);
v_v_1230_ = lean_ctor_get(v_r_1053_, 2);
v_l_1231_ = lean_ctor_get(v_r_1053_, 3);
lean_inc(v_l_1231_);
v_r_1232_ = lean_ctor_get(v_r_1053_, 4);
v___x_1233_ = lean_unsigned_to_nat(1u);
v___x_1234_ = lean_nat_dec_lt(v_size_1223_, v_size_1228_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1370_; 
lean_inc(v_l_1226_);
lean_inc(v_v_1225_);
lean_inc(v_k_1224_);
v_isSharedCheck_1370_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1370_ == 0)
{
lean_object* v_unused_1371_; lean_object* v_unused_1372_; lean_object* v_unused_1373_; lean_object* v_unused_1374_; lean_object* v_unused_1375_; 
v_unused_1371_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1371_);
v_unused_1372_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1372_);
v_unused_1373_ = lean_ctor_get(v_l_1052_, 2);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v_l_1052_, 1);
lean_dec(v_unused_1374_);
v_unused_1375_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1375_);
v___x_1236_ = v_l_1052_;
v_isShared_1237_ = v_isSharedCheck_1370_;
goto v_resetjp_1235_;
}
else
{
lean_dec(v_l_1052_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1370_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; lean_object* v_tree_1239_; 
v___x_1238_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1224_, v_v_1225_, v_l_1226_, v_r_1227_);
v_tree_1239_ = lean_ctor_get(v___x_1238_, 2);
if (!lean_is_scalar(v_tree_1239_))
{
lean_object* v_k_1240_; lean_object* v_v_1241_; lean_object* v_size_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; uint8_t v___x_1245_; 
lean_inc_ref(v_tree_1239_);
v_k_1240_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_k_1240_);
v_v_1241_ = lean_ctor_get(v___x_1238_, 1);
lean_inc(v_v_1241_);
lean_dec_ref(v___x_1238_);
v_size_1242_ = lean_ctor_get(v_tree_1239_, 0);
v___x_1243_ = lean_unsigned_to_nat(3u);
v___x_1244_ = lean_nat_mul(v___x_1243_, v_size_1242_);
v___x_1245_ = lean_nat_dec_lt(v___x_1244_, v_size_1228_);
lean_dec(v___x_1244_);
if (v___x_1245_ == 0)
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1249_; 
lean_dec(v_l_1231_);
v___x_1246_ = lean_nat_add(v___x_1233_, v_size_1242_);
v___x_1247_ = lean_nat_add(v___x_1246_, v_size_1228_);
lean_dec(v___x_1246_);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_r_1053_);
lean_ctor_set(v___x_1236_, 3, v_tree_1239_);
lean_ctor_set(v___x_1236_, 2, v_v_1241_);
lean_ctor_set(v___x_1236_, 1, v_k_1240_);
lean_ctor_set(v___x_1236_, 0, v___x_1247_);
v___x_1249_ = v___x_1236_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v___x_1247_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_k_1240_);
lean_ctor_set(v_reuseFailAlloc_1250_, 2, v_v_1241_);
lean_ctor_set(v_reuseFailAlloc_1250_, 3, v_tree_1239_);
lean_ctor_set(v_reuseFailAlloc_1250_, 4, v_r_1053_);
v___x_1249_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
return v___x_1249_;
}
}
else
{
lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1305_; 
lean_inc(v_r_1232_);
lean_inc(v_v_1230_);
lean_inc(v_k_1229_);
lean_inc(v_size_1228_);
v_isSharedCheck_1305_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1305_ == 0)
{
lean_object* v_unused_1306_; lean_object* v_unused_1307_; lean_object* v_unused_1308_; lean_object* v_unused_1309_; lean_object* v_unused_1310_; 
v_unused_1306_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1306_);
v_unused_1307_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1307_);
v_unused_1308_ = lean_ctor_get(v_r_1053_, 2);
lean_dec(v_unused_1308_);
v_unused_1309_ = lean_ctor_get(v_r_1053_, 1);
lean_dec(v_unused_1309_);
v_unused_1310_ = lean_ctor_get(v_r_1053_, 0);
lean_dec(v_unused_1310_);
v___x_1252_ = v_r_1053_;
v_isShared_1253_ = v_isSharedCheck_1305_;
goto v_resetjp_1251_;
}
else
{
lean_dec(v_r_1053_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1305_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v_size_1254_; lean_object* v_k_1255_; lean_object* v_v_1256_; lean_object* v_l_1257_; lean_object* v_r_1258_; lean_object* v_size_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v_size_1254_ = lean_ctor_get(v_l_1231_, 0);
v_k_1255_ = lean_ctor_get(v_l_1231_, 1);
v_v_1256_ = lean_ctor_get(v_l_1231_, 2);
v_l_1257_ = lean_ctor_get(v_l_1231_, 3);
v_r_1258_ = lean_ctor_get(v_l_1231_, 4);
v_size_1259_ = lean_ctor_get(v_r_1232_, 0);
v___x_1260_ = lean_unsigned_to_nat(2u);
v___x_1261_ = lean_nat_mul(v___x_1260_, v_size_1259_);
v___x_1262_ = lean_nat_dec_lt(v_size_1254_, v___x_1261_);
lean_dec(v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1290_; 
lean_inc(v_r_1258_);
lean_inc(v_l_1257_);
lean_inc(v_v_1256_);
lean_inc(v_k_1255_);
v_isSharedCheck_1290_ = !lean_is_exclusive(v_l_1231_);
if (v_isSharedCheck_1290_ == 0)
{
lean_object* v_unused_1291_; lean_object* v_unused_1292_; lean_object* v_unused_1293_; lean_object* v_unused_1294_; lean_object* v_unused_1295_; 
v_unused_1291_ = lean_ctor_get(v_l_1231_, 4);
lean_dec(v_unused_1291_);
v_unused_1292_ = lean_ctor_get(v_l_1231_, 3);
lean_dec(v_unused_1292_);
v_unused_1293_ = lean_ctor_get(v_l_1231_, 2);
lean_dec(v_unused_1293_);
v_unused_1294_ = lean_ctor_get(v_l_1231_, 1);
lean_dec(v_unused_1294_);
v_unused_1295_ = lean_ctor_get(v_l_1231_, 0);
lean_dec(v_unused_1295_);
v___x_1264_ = v_l_1231_;
v_isShared_1265_ = v_isSharedCheck_1290_;
goto v_resetjp_1263_;
}
else
{
lean_dec(v_l_1231_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1290_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1280_; 
v___x_1266_ = lean_nat_add(v___x_1233_, v_size_1242_);
v___x_1267_ = lean_nat_add(v___x_1266_, v_size_1228_);
lean_dec(v_size_1228_);
if (!lean_is_scalar(v_l_1257_))
{
lean_object* v_size_1288_; 
v_size_1288_ = lean_ctor_get(v_l_1257_, 0);
lean_inc(v_size_1288_);
v___y_1280_ = v_size_1288_;
goto v___jp_1279_;
}
else
{
lean_object* v___x_1289_; 
v___x_1289_ = lean_unsigned_to_nat(0u);
v___y_1280_ = v___x_1289_;
goto v___jp_1279_;
}
v___jp_1268_:
{
lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1272_ = lean_nat_add(v___y_1269_, v___y_1271_);
lean_dec(v___y_1271_);
lean_dec(v___y_1269_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 4, v_r_1232_);
lean_ctor_set(v___x_1264_, 3, v_r_1258_);
lean_ctor_set(v___x_1264_, 2, v_v_1230_);
lean_ctor_set(v___x_1264_, 1, v_k_1229_);
lean_ctor_set(v___x_1264_, 0, v___x_1272_);
v___x_1274_ = v___x_1264_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1272_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v_k_1229_);
lean_ctor_set(v_reuseFailAlloc_1278_, 2, v_v_1230_);
lean_ctor_set(v_reuseFailAlloc_1278_, 3, v_r_1258_);
lean_ctor_set(v_reuseFailAlloc_1278_, 4, v_r_1232_);
v___x_1274_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
lean_object* v___x_1276_; 
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 4, v___x_1274_);
lean_ctor_set(v___x_1252_, 3, v___y_1270_);
lean_ctor_set(v___x_1252_, 2, v_v_1256_);
lean_ctor_set(v___x_1252_, 1, v_k_1255_);
lean_ctor_set(v___x_1252_, 0, v___x_1267_);
v___x_1276_ = v___x_1252_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v___x_1267_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_k_1255_);
lean_ctor_set(v_reuseFailAlloc_1277_, 2, v_v_1256_);
lean_ctor_set(v_reuseFailAlloc_1277_, 3, v___y_1270_);
lean_ctor_set(v_reuseFailAlloc_1277_, 4, v___x_1274_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
}
v___jp_1279_:
{
lean_object* v___x_1281_; lean_object* v___x_1283_; 
v___x_1281_ = lean_nat_add(v___x_1266_, v___y_1280_);
lean_dec(v___y_1280_);
lean_dec(v___x_1266_);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_l_1257_);
lean_ctor_set(v___x_1236_, 3, v_tree_1239_);
lean_ctor_set(v___x_1236_, 2, v_v_1241_);
lean_ctor_set(v___x_1236_, 1, v_k_1240_);
lean_ctor_set(v___x_1236_, 0, v___x_1281_);
v___x_1283_ = v___x_1236_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v___x_1281_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v_k_1240_);
lean_ctor_set(v_reuseFailAlloc_1287_, 2, v_v_1241_);
lean_ctor_set(v_reuseFailAlloc_1287_, 3, v_tree_1239_);
lean_ctor_set(v_reuseFailAlloc_1287_, 4, v_l_1257_);
v___x_1283_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1284_; 
v___x_1284_ = lean_nat_add(v___x_1233_, v_size_1259_);
if (!lean_is_scalar(v_r_1258_))
{
lean_object* v_size_1285_; 
v_size_1285_ = lean_ctor_get(v_r_1258_, 0);
lean_inc(v_size_1285_);
v___y_1269_ = v___x_1284_;
v___y_1270_ = v___x_1283_;
v___y_1271_ = v_size_1285_;
goto v___jp_1268_;
}
else
{
lean_object* v___x_1286_; 
v___x_1286_ = lean_unsigned_to_nat(0u);
v___y_1269_ = v___x_1284_;
v___y_1270_ = v___x_1283_;
v___y_1271_ = v___x_1286_;
goto v___jp_1268_;
}
}
}
}
}
else
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1300_; 
v___x_1296_ = lean_nat_add(v___x_1233_, v_size_1242_);
v___x_1297_ = lean_nat_add(v___x_1296_, v_size_1228_);
lean_dec(v_size_1228_);
v___x_1298_ = lean_nat_add(v___x_1296_, v_size_1254_);
lean_dec(v___x_1296_);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 4, v_l_1231_);
lean_ctor_set(v___x_1252_, 3, v_tree_1239_);
lean_ctor_set(v___x_1252_, 2, v_v_1241_);
lean_ctor_set(v___x_1252_, 1, v_k_1240_);
lean_ctor_set(v___x_1252_, 0, v___x_1298_);
v___x_1300_ = v___x_1252_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v___x_1298_);
lean_ctor_set(v_reuseFailAlloc_1304_, 1, v_k_1240_);
lean_ctor_set(v_reuseFailAlloc_1304_, 2, v_v_1241_);
lean_ctor_set(v_reuseFailAlloc_1304_, 3, v_tree_1239_);
lean_ctor_set(v_reuseFailAlloc_1304_, 4, v_l_1231_);
v___x_1300_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
lean_object* v___x_1302_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_r_1232_);
lean_ctor_set(v___x_1236_, 3, v___x_1300_);
lean_ctor_set(v___x_1236_, 2, v_v_1230_);
lean_ctor_set(v___x_1236_, 1, v_k_1229_);
lean_ctor_set(v___x_1236_, 0, v___x_1297_);
v___x_1302_ = v___x_1236_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_k_1229_);
lean_ctor_set(v_reuseFailAlloc_1303_, 2, v_v_1230_);
lean_ctor_set(v_reuseFailAlloc_1303_, 3, v___x_1300_);
lean_ctor_set(v_reuseFailAlloc_1303_, 4, v_r_1232_);
v___x_1302_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
return v___x_1302_;
}
}
}
}
}
}
else
{
lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1364_; 
lean_inc(v_r_1232_);
lean_inc(v_v_1230_);
lean_inc(v_k_1229_);
lean_inc(v_size_1228_);
v_isSharedCheck_1364_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1364_ == 0)
{
lean_object* v_unused_1365_; lean_object* v_unused_1366_; lean_object* v_unused_1367_; lean_object* v_unused_1368_; lean_object* v_unused_1369_; 
v_unused_1365_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1365_);
v_unused_1366_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1366_);
v_unused_1367_ = lean_ctor_get(v_r_1053_, 2);
lean_dec(v_unused_1367_);
v_unused_1368_ = lean_ctor_get(v_r_1053_, 1);
lean_dec(v_unused_1368_);
v_unused_1369_ = lean_ctor_get(v_r_1053_, 0);
lean_dec(v_unused_1369_);
v___x_1312_ = v_r_1053_;
v_isShared_1313_ = v_isSharedCheck_1364_;
goto v_resetjp_1311_;
}
else
{
lean_dec(v_r_1053_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1364_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
if (!lean_is_scalar(v_l_1231_))
{
if (!lean_is_scalar(v_r_1232_))
{
lean_object* v_k_1314_; lean_object* v_v_1315_; lean_object* v_size_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1320_; 
lean_inc(v_tree_1239_);
v_k_1314_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_k_1314_);
v_v_1315_ = lean_ctor_get(v___x_1238_, 1);
lean_inc(v_v_1315_);
lean_dec_ref(v___x_1238_);
v_size_1316_ = lean_ctor_get(v_l_1231_, 0);
v___x_1317_ = lean_nat_add(v___x_1233_, v_size_1228_);
lean_dec(v_size_1228_);
v___x_1318_ = lean_nat_add(v___x_1233_, v_size_1316_);
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 4, v_l_1231_);
lean_ctor_set(v___x_1312_, 3, v_tree_1239_);
lean_ctor_set(v___x_1312_, 2, v_v_1315_);
lean_ctor_set(v___x_1312_, 1, v_k_1314_);
lean_ctor_set(v___x_1312_, 0, v___x_1318_);
v___x_1320_ = v___x_1312_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1318_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v_k_1314_);
lean_ctor_set(v_reuseFailAlloc_1324_, 2, v_v_1315_);
lean_ctor_set(v_reuseFailAlloc_1324_, 3, v_tree_1239_);
lean_ctor_set(v_reuseFailAlloc_1324_, 4, v_l_1231_);
v___x_1320_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
lean_object* v___x_1322_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_r_1232_);
lean_ctor_set(v___x_1236_, 3, v___x_1320_);
lean_ctor_set(v___x_1236_, 2, v_v_1230_);
lean_ctor_set(v___x_1236_, 1, v_k_1229_);
lean_ctor_set(v___x_1236_, 0, v___x_1317_);
v___x_1322_ = v___x_1236_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v___x_1317_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v_k_1229_);
lean_ctor_set(v_reuseFailAlloc_1323_, 2, v_v_1230_);
lean_ctor_set(v_reuseFailAlloc_1323_, 3, v___x_1320_);
lean_ctor_set(v_reuseFailAlloc_1323_, 4, v_r_1232_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
}
else
{
lean_object* v_k_1325_; lean_object* v_v_1326_; lean_object* v_k_1327_; lean_object* v_v_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1342_; 
lean_dec(v_size_1228_);
v_k_1325_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_k_1325_);
v_v_1326_ = lean_ctor_get(v___x_1238_, 1);
lean_inc(v_v_1326_);
lean_dec_ref(v___x_1238_);
v_k_1327_ = lean_ctor_get(v_l_1231_, 1);
v_v_1328_ = lean_ctor_get(v_l_1231_, 2);
v_isSharedCheck_1342_ = !lean_is_exclusive(v_l_1231_);
if (v_isSharedCheck_1342_ == 0)
{
lean_object* v_unused_1343_; lean_object* v_unused_1344_; lean_object* v_unused_1345_; 
v_unused_1343_ = lean_ctor_get(v_l_1231_, 4);
lean_dec(v_unused_1343_);
v_unused_1344_ = lean_ctor_get(v_l_1231_, 3);
lean_dec(v_unused_1344_);
v_unused_1345_ = lean_ctor_get(v_l_1231_, 0);
lean_dec(v_unused_1345_);
v___x_1330_ = v_l_1231_;
v_isShared_1331_ = v_isSharedCheck_1342_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_v_1328_);
lean_inc(v_k_1327_);
lean_dec(v_l_1231_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1342_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v___x_1332_; lean_object* v___x_1334_; 
v___x_1332_ = lean_unsigned_to_nat(3u);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 4, v_r_1232_);
lean_ctor_set(v___x_1330_, 3, v_r_1232_);
lean_ctor_set(v___x_1330_, 2, v_v_1326_);
lean_ctor_set(v___x_1330_, 1, v_k_1325_);
lean_ctor_set(v___x_1330_, 0, v___x_1233_);
v___x_1334_ = v___x_1330_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_k_1325_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v_v_1326_);
lean_ctor_set(v_reuseFailAlloc_1341_, 3, v_r_1232_);
lean_ctor_set(v_reuseFailAlloc_1341_, 4, v_r_1232_);
v___x_1334_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
lean_object* v___x_1336_; 
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 3, v_r_1232_);
lean_ctor_set(v___x_1312_, 0, v___x_1233_);
v___x_1336_ = v___x_1312_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_k_1229_);
lean_ctor_set(v_reuseFailAlloc_1340_, 2, v_v_1230_);
lean_ctor_set(v_reuseFailAlloc_1340_, 3, v_r_1232_);
lean_ctor_set(v_reuseFailAlloc_1340_, 4, v_r_1232_);
v___x_1336_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1338_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v___x_1336_);
lean_ctor_set(v___x_1236_, 3, v___x_1334_);
lean_ctor_set(v___x_1236_, 2, v_v_1328_);
lean_ctor_set(v___x_1236_, 1, v_k_1327_);
lean_ctor_set(v___x_1236_, 0, v___x_1332_);
v___x_1338_ = v___x_1236_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1332_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_k_1327_);
lean_ctor_set(v_reuseFailAlloc_1339_, 2, v_v_1328_);
lean_ctor_set(v_reuseFailAlloc_1339_, 3, v___x_1334_);
lean_ctor_set(v_reuseFailAlloc_1339_, 4, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1232_))
{
lean_object* v_k_1346_; lean_object* v_v_1347_; lean_object* v___x_1348_; lean_object* v___x_1350_; 
lean_dec(v_size_1228_);
v_k_1346_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_k_1346_);
v_v_1347_ = lean_ctor_get(v___x_1238_, 1);
lean_inc(v_v_1347_);
lean_dec_ref(v___x_1238_);
v___x_1348_ = lean_unsigned_to_nat(3u);
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 4, v_l_1231_);
lean_ctor_set(v___x_1312_, 2, v_v_1347_);
lean_ctor_set(v___x_1312_, 1, v_k_1346_);
lean_ctor_set(v___x_1312_, 0, v___x_1233_);
v___x_1350_ = v___x_1312_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_k_1346_);
lean_ctor_set(v_reuseFailAlloc_1354_, 2, v_v_1347_);
lean_ctor_set(v_reuseFailAlloc_1354_, 3, v_l_1231_);
lean_ctor_set(v_reuseFailAlloc_1354_, 4, v_l_1231_);
v___x_1350_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
lean_object* v___x_1352_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v_r_1232_);
lean_ctor_set(v___x_1236_, 3, v___x_1350_);
lean_ctor_set(v___x_1236_, 2, v_v_1230_);
lean_ctor_set(v___x_1236_, 1, v_k_1229_);
lean_ctor_set(v___x_1236_, 0, v___x_1348_);
v___x_1352_ = v___x_1236_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v___x_1348_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v_k_1229_);
lean_ctor_set(v_reuseFailAlloc_1353_, 2, v_v_1230_);
lean_ctor_set(v_reuseFailAlloc_1353_, 3, v___x_1350_);
lean_ctor_set(v_reuseFailAlloc_1353_, 4, v_r_1232_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
else
{
lean_object* v_k_1355_; lean_object* v_v_1356_; lean_object* v___x_1358_; 
v_k_1355_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_k_1355_);
v_v_1356_ = lean_ctor_get(v___x_1238_, 1);
lean_inc(v_v_1356_);
lean_dec_ref(v___x_1238_);
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 3, v_r_1232_);
v___x_1358_ = v___x_1312_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v_size_1228_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_k_1229_);
lean_ctor_set(v_reuseFailAlloc_1363_, 2, v_v_1230_);
lean_ctor_set(v_reuseFailAlloc_1363_, 3, v_r_1232_);
lean_ctor_set(v_reuseFailAlloc_1363_, 4, v_r_1232_);
v___x_1358_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
lean_object* v___x_1359_; lean_object* v___x_1361_; 
v___x_1359_ = lean_unsigned_to_nat(2u);
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 4, v___x_1358_);
lean_ctor_set(v___x_1236_, 3, v_r_1232_);
lean_ctor_set(v___x_1236_, 2, v_v_1356_);
lean_ctor_set(v___x_1236_, 1, v_k_1355_);
lean_ctor_set(v___x_1236_, 0, v___x_1359_);
v___x_1361_ = v___x_1236_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_k_1355_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v_v_1356_);
lean_ctor_set(v_reuseFailAlloc_1362_, 3, v_r_1232_);
lean_ctor_set(v_reuseFailAlloc_1362_, 4, v___x_1358_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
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
lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1528_; 
lean_inc(v_r_1232_);
lean_inc(v_v_1230_);
lean_inc(v_k_1229_);
v_isSharedCheck_1528_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1528_ == 0)
{
lean_object* v_unused_1529_; lean_object* v_unused_1530_; lean_object* v_unused_1531_; lean_object* v_unused_1532_; lean_object* v_unused_1533_; 
v_unused_1529_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1529_);
v_unused_1530_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1530_);
v_unused_1531_ = lean_ctor_get(v_r_1053_, 2);
lean_dec(v_unused_1531_);
v_unused_1532_ = lean_ctor_get(v_r_1053_, 1);
lean_dec(v_unused_1532_);
v_unused_1533_ = lean_ctor_get(v_r_1053_, 0);
lean_dec(v_unused_1533_);
v___x_1377_ = v_r_1053_;
v_isShared_1378_ = v_isSharedCheck_1528_;
goto v_resetjp_1376_;
}
else
{
lean_dec(v_r_1053_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1528_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1379_; lean_object* v_tree_1380_; 
v___x_1379_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1229_, v_v_1230_, v_l_1231_, v_r_1232_);
v_tree_1380_ = lean_ctor_get(v___x_1379_, 2);
lean_inc(v_tree_1380_);
if (!lean_is_scalar(v_tree_1380_))
{
lean_object* v_k_1381_; lean_object* v_v_1382_; lean_object* v_size_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; uint8_t v___x_1386_; 
v_k_1381_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_k_1381_);
v_v_1382_ = lean_ctor_get(v___x_1379_, 1);
lean_inc(v_v_1382_);
lean_dec_ref(v___x_1379_);
v_size_1383_ = lean_ctor_get(v_tree_1380_, 0);
v___x_1384_ = lean_unsigned_to_nat(3u);
v___x_1385_ = lean_nat_mul(v___x_1384_, v_size_1383_);
v___x_1386_ = lean_nat_dec_lt(v___x_1385_, v_size_1223_);
lean_dec(v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1390_; 
lean_dec(v_r_1227_);
v___x_1387_ = lean_nat_add(v___x_1233_, v_size_1223_);
v___x_1388_ = lean_nat_add(v___x_1387_, v_size_1383_);
lean_dec(v___x_1387_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_tree_1380_);
lean_ctor_set(v___x_1377_, 3, v_l_1052_);
lean_ctor_set(v___x_1377_, 2, v_v_1382_);
lean_ctor_set(v___x_1377_, 1, v_k_1381_);
lean_ctor_set(v___x_1377_, 0, v___x_1388_);
v___x_1390_ = v___x_1377_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1388_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v_k_1381_);
lean_ctor_set(v_reuseFailAlloc_1391_, 2, v_v_1382_);
lean_ctor_set(v_reuseFailAlloc_1391_, 3, v_l_1052_);
lean_ctor_set(v_reuseFailAlloc_1391_, 4, v_tree_1380_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
return v___x_1390_;
}
}
else
{
lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1457_; 
lean_inc(v_l_1226_);
lean_inc(v_v_1225_);
lean_inc(v_k_1224_);
lean_inc(v_size_1223_);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1457_ == 0)
{
lean_object* v_unused_1458_; lean_object* v_unused_1459_; lean_object* v_unused_1460_; lean_object* v_unused_1461_; lean_object* v_unused_1462_; 
v_unused_1458_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1458_);
v_unused_1459_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1459_);
v_unused_1460_ = lean_ctor_get(v_l_1052_, 2);
lean_dec(v_unused_1460_);
v_unused_1461_ = lean_ctor_get(v_l_1052_, 1);
lean_dec(v_unused_1461_);
v_unused_1462_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1462_);
v___x_1393_ = v_l_1052_;
v_isShared_1394_ = v_isSharedCheck_1457_;
goto v_resetjp_1392_;
}
else
{
lean_dec(v_l_1052_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1457_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v_size_1395_; lean_object* v_size_1396_; lean_object* v_k_1397_; lean_object* v_v_1398_; lean_object* v_l_1399_; lean_object* v_r_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v_size_1395_ = lean_ctor_get(v_l_1226_, 0);
v_size_1396_ = lean_ctor_get(v_r_1227_, 0);
v_k_1397_ = lean_ctor_get(v_r_1227_, 1);
v_v_1398_ = lean_ctor_get(v_r_1227_, 2);
v_l_1399_ = lean_ctor_get(v_r_1227_, 3);
v_r_1400_ = lean_ctor_get(v_r_1227_, 4);
v___x_1401_ = lean_unsigned_to_nat(2u);
v___x_1402_ = lean_nat_mul(v___x_1401_, v_size_1395_);
v___x_1403_ = lean_nat_dec_lt(v_size_1396_, v___x_1402_);
lean_dec(v___x_1402_);
if (v___x_1403_ == 0)
{
lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1441_; 
lean_inc(v_r_1400_);
lean_inc(v_l_1399_);
lean_inc(v_v_1398_);
lean_inc(v_k_1397_);
lean_del_object(v___x_1393_);
v_isSharedCheck_1441_ = !lean_is_exclusive(v_r_1227_);
if (v_isSharedCheck_1441_ == 0)
{
lean_object* v_unused_1442_; lean_object* v_unused_1443_; lean_object* v_unused_1444_; lean_object* v_unused_1445_; lean_object* v_unused_1446_; 
v_unused_1442_ = lean_ctor_get(v_r_1227_, 4);
lean_dec(v_unused_1442_);
v_unused_1443_ = lean_ctor_get(v_r_1227_, 3);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_r_1227_, 2);
lean_dec(v_unused_1444_);
v_unused_1445_ = lean_ctor_get(v_r_1227_, 1);
lean_dec(v_unused_1445_);
v_unused_1446_ = lean_ctor_get(v_r_1227_, 0);
lean_dec(v_unused_1446_);
v___x_1405_ = v_r_1227_;
v_isShared_1406_ = v_isSharedCheck_1441_;
goto v_resetjp_1404_;
}
else
{
lean_dec(v_r_1227_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1441_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___x_1429_; lean_object* v___y_1431_; 
v___x_1407_ = lean_nat_add(v___x_1233_, v_size_1223_);
lean_dec(v_size_1223_);
v___x_1408_ = lean_nat_add(v___x_1407_, v_size_1383_);
lean_dec(v___x_1407_);
v___x_1429_ = lean_nat_add(v___x_1233_, v_size_1395_);
if (!lean_is_scalar(v_l_1399_))
{
lean_object* v_size_1439_; 
v_size_1439_ = lean_ctor_get(v_l_1399_, 0);
lean_inc(v_size_1439_);
v___y_1431_ = v_size_1439_;
goto v___jp_1430_;
}
else
{
lean_object* v___x_1440_; 
v___x_1440_ = lean_unsigned_to_nat(0u);
v___y_1431_ = v___x_1440_;
goto v___jp_1430_;
}
v___jp_1409_:
{
lean_object* v___x_1413_; lean_object* v___x_1415_; 
v___x_1413_ = lean_nat_add(v___y_1410_, v___y_1412_);
lean_dec(v___y_1412_);
lean_dec(v___y_1410_);
lean_inc_ref(v_tree_1380_);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 4, v_tree_1380_);
lean_ctor_set(v___x_1405_, 3, v_r_1400_);
lean_ctor_set(v___x_1405_, 2, v_v_1382_);
lean_ctor_set(v___x_1405_, 1, v_k_1381_);
lean_ctor_set(v___x_1405_, 0, v___x_1413_);
v___x_1415_ = v___x_1405_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___x_1413_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v_k_1381_);
lean_ctor_set(v_reuseFailAlloc_1428_, 2, v_v_1382_);
lean_ctor_set(v_reuseFailAlloc_1428_, 3, v_r_1400_);
lean_ctor_set(v_reuseFailAlloc_1428_, 4, v_tree_1380_);
v___x_1415_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1422_; 
v_isSharedCheck_1422_ = !lean_is_exclusive(v_tree_1380_);
if (v_isSharedCheck_1422_ == 0)
{
lean_object* v_unused_1423_; lean_object* v_unused_1424_; lean_object* v_unused_1425_; lean_object* v_unused_1426_; lean_object* v_unused_1427_; 
v_unused_1423_ = lean_ctor_get(v_tree_1380_, 4);
lean_dec(v_unused_1423_);
v_unused_1424_ = lean_ctor_get(v_tree_1380_, 3);
lean_dec(v_unused_1424_);
v_unused_1425_ = lean_ctor_get(v_tree_1380_, 2);
lean_dec(v_unused_1425_);
v_unused_1426_ = lean_ctor_get(v_tree_1380_, 1);
lean_dec(v_unused_1426_);
v_unused_1427_ = lean_ctor_get(v_tree_1380_, 0);
lean_dec(v_unused_1427_);
v___x_1417_ = v_tree_1380_;
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
else
{
lean_dec(v_tree_1380_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1420_; 
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 4, v___x_1415_);
lean_ctor_set(v___x_1417_, 3, v___y_1411_);
lean_ctor_set(v___x_1417_, 2, v_v_1398_);
lean_ctor_set(v___x_1417_, 1, v_k_1397_);
lean_ctor_set(v___x_1417_, 0, v___x_1408_);
v___x_1420_ = v___x_1417_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_k_1397_);
lean_ctor_set(v_reuseFailAlloc_1421_, 2, v_v_1398_);
lean_ctor_set(v_reuseFailAlloc_1421_, 3, v___y_1411_);
lean_ctor_set(v_reuseFailAlloc_1421_, 4, v___x_1415_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
v___jp_1430_:
{
lean_object* v___x_1432_; lean_object* v___x_1434_; 
v___x_1432_ = lean_nat_add(v___x_1429_, v___y_1431_);
lean_dec(v___y_1431_);
lean_dec(v___x_1429_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_l_1399_);
lean_ctor_set(v___x_1377_, 3, v_l_1226_);
lean_ctor_set(v___x_1377_, 2, v_v_1225_);
lean_ctor_set(v___x_1377_, 1, v_k_1224_);
lean_ctor_set(v___x_1377_, 0, v___x_1432_);
v___x_1434_ = v___x_1377_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1438_, 1, v_k_1224_);
lean_ctor_set(v_reuseFailAlloc_1438_, 2, v_v_1225_);
lean_ctor_set(v_reuseFailAlloc_1438_, 3, v_l_1226_);
lean_ctor_set(v_reuseFailAlloc_1438_, 4, v_l_1399_);
v___x_1434_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_nat_add(v___x_1233_, v_size_1383_);
if (!lean_is_scalar(v_r_1400_))
{
lean_object* v_size_1436_; 
v_size_1436_ = lean_ctor_get(v_r_1400_, 0);
lean_inc(v_size_1436_);
v___y_1410_ = v___x_1435_;
v___y_1411_ = v___x_1434_;
v___y_1412_ = v_size_1436_;
goto v___jp_1409_;
}
else
{
lean_object* v___x_1437_; 
v___x_1437_ = lean_unsigned_to_nat(0u);
v___y_1410_ = v___x_1435_;
v___y_1411_ = v___x_1434_;
v___y_1412_ = v___x_1437_;
goto v___jp_1409_;
}
}
}
}
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1447_ = lean_nat_add(v___x_1233_, v_size_1223_);
lean_dec(v_size_1223_);
v___x_1448_ = lean_nat_add(v___x_1447_, v_size_1383_);
lean_dec(v___x_1447_);
v___x_1449_ = lean_nat_add(v___x_1233_, v_size_1383_);
v___x_1450_ = lean_nat_add(v___x_1449_, v_size_1396_);
lean_dec(v___x_1449_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_tree_1380_);
lean_ctor_set(v___x_1377_, 3, v_r_1227_);
lean_ctor_set(v___x_1377_, 2, v_v_1382_);
lean_ctor_set(v___x_1377_, 1, v_k_1381_);
lean_ctor_set(v___x_1377_, 0, v___x_1450_);
v___x_1452_ = v___x_1377_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1450_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_k_1381_);
lean_ctor_set(v_reuseFailAlloc_1456_, 2, v_v_1382_);
lean_ctor_set(v_reuseFailAlloc_1456_, 3, v_r_1227_);
lean_ctor_set(v_reuseFailAlloc_1456_, 4, v_tree_1380_);
v___x_1452_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1454_; 
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 4, v___x_1452_);
lean_ctor_set(v___x_1393_, 0, v___x_1448_);
v___x_1454_ = v___x_1393_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1455_, 1, v_k_1224_);
lean_ctor_set(v_reuseFailAlloc_1455_, 2, v_v_1225_);
lean_ctor_set(v_reuseFailAlloc_1455_, 3, v_l_1226_);
lean_ctor_set(v_reuseFailAlloc_1455_, 4, v___x_1452_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1226_))
{
lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1486_; 
lean_inc_ref(v_l_1226_);
lean_inc(v_v_1225_);
lean_inc(v_k_1224_);
lean_inc(v_size_1223_);
v_isSharedCheck_1486_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1486_ == 0)
{
lean_object* v_unused_1487_; lean_object* v_unused_1488_; lean_object* v_unused_1489_; lean_object* v_unused_1490_; lean_object* v_unused_1491_; 
v_unused_1487_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1487_);
v_unused_1488_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1488_);
v_unused_1489_ = lean_ctor_get(v_l_1052_, 2);
lean_dec(v_unused_1489_);
v_unused_1490_ = lean_ctor_get(v_l_1052_, 1);
lean_dec(v_unused_1490_);
v_unused_1491_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1491_);
v___x_1464_ = v_l_1052_;
v_isShared_1465_ = v_isSharedCheck_1486_;
goto v_resetjp_1463_;
}
else
{
lean_dec(v_l_1052_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1486_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
if (!lean_is_scalar(v_r_1227_))
{
lean_object* v_k_1466_; lean_object* v_v_1467_; lean_object* v_size_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1472_; 
v_k_1466_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_k_1466_);
v_v_1467_ = lean_ctor_get(v___x_1379_, 1);
lean_inc(v_v_1467_);
lean_dec_ref(v___x_1379_);
v_size_1468_ = lean_ctor_get(v_r_1227_, 0);
v___x_1469_ = lean_nat_add(v___x_1233_, v_size_1223_);
lean_dec(v_size_1223_);
v___x_1470_ = lean_nat_add(v___x_1233_, v_size_1468_);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_tree_1380_);
lean_ctor_set(v___x_1377_, 3, v_r_1227_);
lean_ctor_set(v___x_1377_, 2, v_v_1467_);
lean_ctor_set(v___x_1377_, 1, v_k_1466_);
lean_ctor_set(v___x_1377_, 0, v___x_1470_);
v___x_1472_ = v___x_1377_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v_k_1466_);
lean_ctor_set(v_reuseFailAlloc_1476_, 2, v_v_1467_);
lean_ctor_set(v_reuseFailAlloc_1476_, 3, v_r_1227_);
lean_ctor_set(v_reuseFailAlloc_1476_, 4, v_tree_1380_);
v___x_1472_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
lean_object* v___x_1474_; 
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 4, v___x_1472_);
lean_ctor_set(v___x_1464_, 0, v___x_1469_);
v___x_1474_ = v___x_1464_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v___x_1469_);
lean_ctor_set(v_reuseFailAlloc_1475_, 1, v_k_1224_);
lean_ctor_set(v_reuseFailAlloc_1475_, 2, v_v_1225_);
lean_ctor_set(v_reuseFailAlloc_1475_, 3, v_l_1226_);
lean_ctor_set(v_reuseFailAlloc_1475_, 4, v___x_1472_);
v___x_1474_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
return v___x_1474_;
}
}
}
else
{
lean_object* v_k_1477_; lean_object* v_v_1478_; lean_object* v___x_1479_; lean_object* v___x_1481_; 
lean_dec(v_size_1223_);
v_k_1477_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_k_1477_);
v_v_1478_ = lean_ctor_get(v___x_1379_, 1);
lean_inc(v_v_1478_);
lean_dec_ref(v___x_1379_);
v___x_1479_ = lean_unsigned_to_nat(3u);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_r_1227_);
lean_ctor_set(v___x_1377_, 3, v_r_1227_);
lean_ctor_set(v___x_1377_, 2, v_v_1478_);
lean_ctor_set(v___x_1377_, 1, v_k_1477_);
lean_ctor_set(v___x_1377_, 0, v___x_1233_);
v___x_1481_ = v___x_1377_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v_k_1477_);
lean_ctor_set(v_reuseFailAlloc_1485_, 2, v_v_1478_);
lean_ctor_set(v_reuseFailAlloc_1485_, 3, v_r_1227_);
lean_ctor_set(v_reuseFailAlloc_1485_, 4, v_r_1227_);
v___x_1481_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
lean_object* v___x_1483_; 
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 4, v___x_1481_);
lean_ctor_set(v___x_1464_, 0, v___x_1479_);
v___x_1483_ = v___x_1464_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v___x_1479_);
lean_ctor_set(v_reuseFailAlloc_1484_, 1, v_k_1224_);
lean_ctor_set(v_reuseFailAlloc_1484_, 2, v_v_1225_);
lean_ctor_set(v_reuseFailAlloc_1484_, 3, v_l_1226_);
lean_ctor_set(v_reuseFailAlloc_1484_, 4, v___x_1481_);
v___x_1483_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
return v___x_1483_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1227_))
{
lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1516_; 
lean_inc(v_l_1226_);
lean_inc(v_v_1225_);
lean_inc(v_k_1224_);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_l_1052_);
if (v_isSharedCheck_1516_ == 0)
{
lean_object* v_unused_1517_; lean_object* v_unused_1518_; lean_object* v_unused_1519_; lean_object* v_unused_1520_; lean_object* v_unused_1521_; 
v_unused_1517_ = lean_ctor_get(v_l_1052_, 4);
lean_dec(v_unused_1517_);
v_unused_1518_ = lean_ctor_get(v_l_1052_, 3);
lean_dec(v_unused_1518_);
v_unused_1519_ = lean_ctor_get(v_l_1052_, 2);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_l_1052_, 1);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_l_1052_, 0);
lean_dec(v_unused_1521_);
v___x_1493_ = v_l_1052_;
v_isShared_1494_ = v_isSharedCheck_1516_;
goto v_resetjp_1492_;
}
else
{
lean_dec(v_l_1052_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1516_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v_k_1495_; lean_object* v_v_1496_; lean_object* v_k_1497_; lean_object* v_v_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1512_; 
v_k_1495_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_k_1495_);
v_v_1496_ = lean_ctor_get(v___x_1379_, 1);
lean_inc(v_v_1496_);
lean_dec_ref(v___x_1379_);
v_k_1497_ = lean_ctor_get(v_r_1227_, 1);
v_v_1498_ = lean_ctor_get(v_r_1227_, 2);
v_isSharedCheck_1512_ = !lean_is_exclusive(v_r_1227_);
if (v_isSharedCheck_1512_ == 0)
{
lean_object* v_unused_1513_; lean_object* v_unused_1514_; lean_object* v_unused_1515_; 
v_unused_1513_ = lean_ctor_get(v_r_1227_, 4);
lean_dec(v_unused_1513_);
v_unused_1514_ = lean_ctor_get(v_r_1227_, 3);
lean_dec(v_unused_1514_);
v_unused_1515_ = lean_ctor_get(v_r_1227_, 0);
lean_dec(v_unused_1515_);
v___x_1500_ = v_r_1227_;
v_isShared_1501_ = v_isSharedCheck_1512_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_v_1498_);
lean_inc(v_k_1497_);
lean_dec(v_r_1227_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1512_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1502_ = lean_unsigned_to_nat(3u);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 4, v_l_1226_);
lean_ctor_set(v___x_1500_, 3, v_l_1226_);
lean_ctor_set(v___x_1500_, 2, v_v_1225_);
lean_ctor_set(v___x_1500_, 1, v_k_1224_);
lean_ctor_set(v___x_1500_, 0, v___x_1233_);
v___x_1504_ = v___x_1500_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_k_1224_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v_v_1225_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_l_1226_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_l_1226_);
v___x_1504_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1506_; 
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_l_1226_);
lean_ctor_set(v___x_1377_, 3, v_l_1226_);
lean_ctor_set(v___x_1377_, 2, v_v_1496_);
lean_ctor_set(v___x_1377_, 1, v_k_1495_);
lean_ctor_set(v___x_1377_, 0, v___x_1233_);
v___x_1506_ = v___x_1377_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_k_1495_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_v_1496_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v_l_1226_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v_l_1226_);
v___x_1506_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1508_; 
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 4, v___x_1506_);
lean_ctor_set(v___x_1493_, 3, v___x_1504_);
lean_ctor_set(v___x_1493_, 2, v_v_1498_);
lean_ctor_set(v___x_1493_, 1, v_k_1497_);
lean_ctor_set(v___x_1493_, 0, v___x_1502_);
v___x_1508_ = v___x_1493_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_k_1497_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_v_1498_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v___x_1504_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v___x_1506_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
return v___x_1508_;
}
}
}
}
}
}
else
{
lean_object* v_k_1522_; lean_object* v_v_1523_; lean_object* v___x_1524_; lean_object* v___x_1526_; 
v_k_1522_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_k_1522_);
v_v_1523_ = lean_ctor_get(v___x_1379_, 1);
lean_inc(v_v_1523_);
lean_dec_ref(v___x_1379_);
v___x_1524_ = lean_unsigned_to_nat(2u);
if (v_isShared_1378_ == 0)
{
lean_ctor_set(v___x_1377_, 4, v_r_1227_);
lean_ctor_set(v___x_1377_, 3, v_l_1052_);
lean_ctor_set(v___x_1377_, 2, v_v_1523_);
lean_ctor_set(v___x_1377_, 1, v_k_1522_);
lean_ctor_set(v___x_1377_, 0, v___x_1524_);
v___x_1526_ = v___x_1377_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v___x_1524_);
lean_ctor_set(v_reuseFailAlloc_1527_, 1, v_k_1522_);
lean_ctor_set(v_reuseFailAlloc_1527_, 2, v_v_1523_);
lean_ctor_set(v_reuseFailAlloc_1527_, 3, v_l_1052_);
lean_ctor_set(v_reuseFailAlloc_1527_, 4, v_r_1227_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
}
}
}
else
{
return v_l_1052_;
}
}
else
{
return v_r_1053_;
}
}
}
else
{
lean_object* v_impl_1534_; lean_object* v___x_1535_; 
v_impl_1534_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1048_, v_l_1052_);
v___x_1535_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1534_))
{
if (!lean_is_scalar(v_r_1053_))
{
lean_object* v_size_1536_; lean_object* v_size_1537_; lean_object* v_k_1538_; lean_object* v_v_1539_; lean_object* v_l_1540_; lean_object* v_r_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; uint8_t v___x_1544_; 
v_size_1536_ = lean_ctor_get(v_impl_1534_, 0);
v_size_1537_ = lean_ctor_get(v_r_1053_, 0);
v_k_1538_ = lean_ctor_get(v_r_1053_, 1);
v_v_1539_ = lean_ctor_get(v_r_1053_, 2);
v_l_1540_ = lean_ctor_get(v_r_1053_, 3);
lean_inc(v_l_1540_);
v_r_1541_ = lean_ctor_get(v_r_1053_, 4);
v___x_1542_ = lean_unsigned_to_nat(3u);
v___x_1543_ = lean_nat_mul(v___x_1542_, v_size_1536_);
v___x_1544_ = lean_nat_dec_lt(v___x_1543_, v_size_1537_);
lean_dec(v___x_1543_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1548_; 
lean_dec(v_l_1540_);
v___x_1545_ = lean_nat_add(v___x_1535_, v_size_1536_);
v___x_1546_ = lean_nat_add(v___x_1545_, v_size_1537_);
lean_dec(v___x_1545_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 3, v_impl_1534_);
lean_ctor_set(v___x_1055_, 0, v___x_1546_);
v___x_1548_ = v___x_1055_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1546_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1549_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1549_, 3, v_impl_1534_);
lean_ctor_set(v_reuseFailAlloc_1549_, 4, v_r_1053_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
else
{
lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1613_; 
lean_inc(v_r_1541_);
lean_inc(v_v_1539_);
lean_inc(v_k_1538_);
lean_inc(v_size_1537_);
v_isSharedCheck_1613_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1613_ == 0)
{
lean_object* v_unused_1614_; lean_object* v_unused_1615_; lean_object* v_unused_1616_; lean_object* v_unused_1617_; lean_object* v_unused_1618_; 
v_unused_1614_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1614_);
v_unused_1615_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1615_);
v_unused_1616_ = lean_ctor_get(v_r_1053_, 2);
lean_dec(v_unused_1616_);
v_unused_1617_ = lean_ctor_get(v_r_1053_, 1);
lean_dec(v_unused_1617_);
v_unused_1618_ = lean_ctor_get(v_r_1053_, 0);
lean_dec(v_unused_1618_);
v___x_1551_ = v_r_1053_;
v_isShared_1552_ = v_isSharedCheck_1613_;
goto v_resetjp_1550_;
}
else
{
lean_dec(v_r_1053_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1613_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v_size_1553_; lean_object* v_k_1554_; lean_object* v_v_1555_; lean_object* v_l_1556_; lean_object* v_r_1557_; lean_object* v_size_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v_size_1553_ = lean_ctor_get(v_l_1540_, 0);
v_k_1554_ = lean_ctor_get(v_l_1540_, 1);
v_v_1555_ = lean_ctor_get(v_l_1540_, 2);
v_l_1556_ = lean_ctor_get(v_l_1540_, 3);
v_r_1557_ = lean_ctor_get(v_l_1540_, 4);
v_size_1558_ = lean_ctor_get(v_r_1541_, 0);
v___x_1559_ = lean_unsigned_to_nat(2u);
v___x_1560_ = lean_nat_mul(v___x_1559_, v_size_1558_);
v___x_1561_ = lean_nat_dec_lt(v_size_1553_, v___x_1560_);
lean_dec(v___x_1560_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1589_; 
lean_inc(v_r_1557_);
lean_inc(v_l_1556_);
lean_inc(v_v_1555_);
lean_inc(v_k_1554_);
v_isSharedCheck_1589_ = !lean_is_exclusive(v_l_1540_);
if (v_isSharedCheck_1589_ == 0)
{
lean_object* v_unused_1590_; lean_object* v_unused_1591_; lean_object* v_unused_1592_; lean_object* v_unused_1593_; lean_object* v_unused_1594_; 
v_unused_1590_ = lean_ctor_get(v_l_1540_, 4);
lean_dec(v_unused_1590_);
v_unused_1591_ = lean_ctor_get(v_l_1540_, 3);
lean_dec(v_unused_1591_);
v_unused_1592_ = lean_ctor_get(v_l_1540_, 2);
lean_dec(v_unused_1592_);
v_unused_1593_ = lean_ctor_get(v_l_1540_, 1);
lean_dec(v_unused_1593_);
v_unused_1594_ = lean_ctor_get(v_l_1540_, 0);
lean_dec(v_unused_1594_);
v___x_1563_ = v_l_1540_;
v_isShared_1564_ = v_isSharedCheck_1589_;
goto v_resetjp_1562_;
}
else
{
lean_dec(v_l_1540_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1589_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___y_1568_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1579_; 
v___x_1565_ = lean_nat_add(v___x_1535_, v_size_1536_);
v___x_1566_ = lean_nat_add(v___x_1565_, v_size_1537_);
lean_dec(v_size_1537_);
if (!lean_is_scalar(v_l_1556_))
{
lean_object* v_size_1587_; 
v_size_1587_ = lean_ctor_get(v_l_1556_, 0);
lean_inc(v_size_1587_);
v___y_1579_ = v_size_1587_;
goto v___jp_1578_;
}
else
{
lean_object* v___x_1588_; 
v___x_1588_ = lean_unsigned_to_nat(0u);
v___y_1579_ = v___x_1588_;
goto v___jp_1578_;
}
v___jp_1567_:
{
lean_object* v___x_1571_; lean_object* v___x_1573_; 
v___x_1571_ = lean_nat_add(v___y_1569_, v___y_1570_);
lean_dec(v___y_1570_);
lean_dec(v___y_1569_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 4, v_r_1541_);
lean_ctor_set(v___x_1563_, 3, v_r_1557_);
lean_ctor_set(v___x_1563_, 2, v_v_1539_);
lean_ctor_set(v___x_1563_, 1, v_k_1538_);
lean_ctor_set(v___x_1563_, 0, v___x_1571_);
v___x_1573_ = v___x_1563_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_k_1538_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v_v_1539_);
lean_ctor_set(v_reuseFailAlloc_1577_, 3, v_r_1557_);
lean_ctor_set(v_reuseFailAlloc_1577_, 4, v_r_1541_);
v___x_1573_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
lean_object* v___x_1575_; 
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 4, v___x_1573_);
lean_ctor_set(v___x_1551_, 3, v___y_1568_);
lean_ctor_set(v___x_1551_, 2, v_v_1555_);
lean_ctor_set(v___x_1551_, 1, v_k_1554_);
lean_ctor_set(v___x_1551_, 0, v___x_1566_);
v___x_1575_ = v___x_1551_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_k_1554_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v_v_1555_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v___y_1568_);
lean_ctor_set(v_reuseFailAlloc_1576_, 4, v___x_1573_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
v___jp_1578_:
{
lean_object* v___x_1580_; lean_object* v___x_1582_; 
v___x_1580_ = lean_nat_add(v___x_1565_, v___y_1579_);
lean_dec(v___y_1579_);
lean_dec(v___x_1565_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_l_1556_);
lean_ctor_set(v___x_1055_, 3, v_impl_1534_);
lean_ctor_set(v___x_1055_, 0, v___x_1580_);
v___x_1582_ = v___x_1055_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1586_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1586_, 3, v_impl_1534_);
lean_ctor_set(v_reuseFailAlloc_1586_, 4, v_l_1556_);
v___x_1582_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_nat_add(v___x_1535_, v_size_1558_);
if (!lean_is_scalar(v_r_1557_))
{
lean_object* v_size_1584_; 
v_size_1584_ = lean_ctor_get(v_r_1557_, 0);
lean_inc(v_size_1584_);
v___y_1568_ = v___x_1582_;
v___y_1569_ = v___x_1583_;
v___y_1570_ = v_size_1584_;
goto v___jp_1567_;
}
else
{
lean_object* v___x_1585_; 
v___x_1585_ = lean_unsigned_to_nat(0u);
v___y_1568_ = v___x_1582_;
v___y_1569_ = v___x_1583_;
v___y_1570_ = v___x_1585_;
goto v___jp_1567_;
}
}
}
}
}
else
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1599_; 
lean_del_object(v___x_1055_);
v___x_1595_ = lean_nat_add(v___x_1535_, v_size_1536_);
v___x_1596_ = lean_nat_add(v___x_1595_, v_size_1537_);
lean_dec(v_size_1537_);
v___x_1597_ = lean_nat_add(v___x_1595_, v_size_1553_);
lean_dec(v___x_1595_);
lean_inc_ref(v_impl_1534_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 4, v_l_1540_);
lean_ctor_set(v___x_1551_, 3, v_impl_1534_);
lean_ctor_set(v___x_1551_, 2, v_v_1051_);
lean_ctor_set(v___x_1551_, 1, v_k_1050_);
lean_ctor_set(v___x_1551_, 0, v___x_1597_);
v___x_1599_ = v___x_1551_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1612_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1612_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1612_, 3, v_impl_1534_);
lean_ctor_set(v_reuseFailAlloc_1612_, 4, v_l_1540_);
v___x_1599_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1606_; 
v_isSharedCheck_1606_ = !lean_is_exclusive(v_impl_1534_);
if (v_isSharedCheck_1606_ == 0)
{
lean_object* v_unused_1607_; lean_object* v_unused_1608_; lean_object* v_unused_1609_; lean_object* v_unused_1610_; lean_object* v_unused_1611_; 
v_unused_1607_ = lean_ctor_get(v_impl_1534_, 4);
lean_dec(v_unused_1607_);
v_unused_1608_ = lean_ctor_get(v_impl_1534_, 3);
lean_dec(v_unused_1608_);
v_unused_1609_ = lean_ctor_get(v_impl_1534_, 2);
lean_dec(v_unused_1609_);
v_unused_1610_ = lean_ctor_get(v_impl_1534_, 1);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_impl_1534_, 0);
lean_dec(v_unused_1611_);
v___x_1601_ = v_impl_1534_;
v_isShared_1602_ = v_isSharedCheck_1606_;
goto v_resetjp_1600_;
}
else
{
lean_dec(v_impl_1534_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1606_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
lean_object* v___x_1604_; 
if (v_isShared_1602_ == 0)
{
lean_ctor_set(v___x_1601_, 4, v_r_1541_);
lean_ctor_set(v___x_1601_, 3, v___x_1599_);
lean_ctor_set(v___x_1601_, 2, v_v_1539_);
lean_ctor_set(v___x_1601_, 1, v_k_1538_);
lean_ctor_set(v___x_1601_, 0, v___x_1596_);
v___x_1604_ = v___x_1601_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1596_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v_k_1538_);
lean_ctor_set(v_reuseFailAlloc_1605_, 2, v_v_1539_);
lean_ctor_set(v_reuseFailAlloc_1605_, 3, v___x_1599_);
lean_ctor_set(v_reuseFailAlloc_1605_, 4, v_r_1541_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1619_; lean_object* v___x_1620_; lean_object* v___x_1622_; 
v_size_1619_ = lean_ctor_get(v_impl_1534_, 0);
v___x_1620_ = lean_nat_add(v___x_1535_, v_size_1619_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 3, v_impl_1534_);
lean_ctor_set(v___x_1055_, 0, v___x_1620_);
v___x_1622_ = v___x_1055_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1623_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1623_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1623_, 3, v_impl_1534_);
lean_ctor_set(v_reuseFailAlloc_1623_, 4, v_r_1053_);
v___x_1622_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
return v___x_1622_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1053_))
{
lean_object* v_l_1624_; 
v_l_1624_ = lean_ctor_get(v_r_1053_, 3);
lean_inc(v_l_1624_);
if (!lean_is_scalar(v_l_1624_))
{
lean_object* v_r_1625_; 
v_r_1625_ = lean_ctor_get(v_r_1053_, 4);
lean_inc(v_r_1625_);
if (!lean_is_scalar(v_r_1625_))
{
lean_object* v_size_1626_; lean_object* v_k_1627_; lean_object* v_v_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1641_; 
v_size_1626_ = lean_ctor_get(v_r_1053_, 0);
v_k_1627_ = lean_ctor_get(v_r_1053_, 1);
v_v_1628_ = lean_ctor_get(v_r_1053_, 2);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1641_ == 0)
{
lean_object* v_unused_1642_; lean_object* v_unused_1643_; 
v_unused_1642_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1643_);
v___x_1630_ = v_r_1053_;
v_isShared_1631_ = v_isSharedCheck_1641_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_v_1628_);
lean_inc(v_k_1627_);
lean_inc(v_size_1626_);
lean_dec(v_r_1053_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1641_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v_size_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1636_; 
v_size_1632_ = lean_ctor_get(v_l_1624_, 0);
v___x_1633_ = lean_nat_add(v___x_1535_, v_size_1626_);
lean_dec(v_size_1626_);
v___x_1634_ = lean_nat_add(v___x_1535_, v_size_1632_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 4, v_l_1624_);
lean_ctor_set(v___x_1630_, 3, v_impl_1534_);
lean_ctor_set(v___x_1630_, 2, v_v_1051_);
lean_ctor_set(v___x_1630_, 1, v_k_1050_);
lean_ctor_set(v___x_1630_, 0, v___x_1634_);
v___x_1636_ = v___x_1630_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1640_, 3, v_impl_1534_);
lean_ctor_set(v_reuseFailAlloc_1640_, 4, v_l_1624_);
v___x_1636_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1638_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_r_1625_);
lean_ctor_set(v___x_1055_, 3, v___x_1636_);
lean_ctor_set(v___x_1055_, 2, v_v_1628_);
lean_ctor_set(v___x_1055_, 1, v_k_1627_);
lean_ctor_set(v___x_1055_, 0, v___x_1633_);
v___x_1638_ = v___x_1055_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1633_);
lean_ctor_set(v_reuseFailAlloc_1639_, 1, v_k_1627_);
lean_ctor_set(v_reuseFailAlloc_1639_, 2, v_v_1628_);
lean_ctor_set(v_reuseFailAlloc_1639_, 3, v___x_1636_);
lean_ctor_set(v_reuseFailAlloc_1639_, 4, v_r_1625_);
v___x_1638_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
return v___x_1638_;
}
}
}
}
else
{
lean_object* v_k_1644_; lean_object* v_v_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1668_; 
v_k_1644_ = lean_ctor_get(v_r_1053_, 1);
v_v_1645_ = lean_ctor_get(v_r_1053_, 2);
v_isSharedCheck_1668_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1668_ == 0)
{
lean_object* v_unused_1669_; lean_object* v_unused_1670_; lean_object* v_unused_1671_; 
v_unused_1669_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1669_);
v_unused_1670_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1670_);
v_unused_1671_ = lean_ctor_get(v_r_1053_, 0);
lean_dec(v_unused_1671_);
v___x_1647_ = v_r_1053_;
v_isShared_1648_ = v_isSharedCheck_1668_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_v_1645_);
lean_inc(v_k_1644_);
lean_dec(v_r_1053_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1668_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
lean_object* v_k_1649_; lean_object* v_v_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1664_; 
v_k_1649_ = lean_ctor_get(v_l_1624_, 1);
v_v_1650_ = lean_ctor_get(v_l_1624_, 2);
v_isSharedCheck_1664_ = !lean_is_exclusive(v_l_1624_);
if (v_isSharedCheck_1664_ == 0)
{
lean_object* v_unused_1665_; lean_object* v_unused_1666_; lean_object* v_unused_1667_; 
v_unused_1665_ = lean_ctor_get(v_l_1624_, 4);
lean_dec(v_unused_1665_);
v_unused_1666_ = lean_ctor_get(v_l_1624_, 3);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v_l_1624_, 0);
lean_dec(v_unused_1667_);
v___x_1652_ = v_l_1624_;
v_isShared_1653_ = v_isSharedCheck_1664_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_v_1650_);
lean_inc(v_k_1649_);
lean_dec(v_l_1624_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1664_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1654_; lean_object* v___x_1656_; 
v___x_1654_ = lean_unsigned_to_nat(3u);
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 4, v_r_1625_);
lean_ctor_set(v___x_1652_, 3, v_r_1625_);
lean_ctor_set(v___x_1652_, 2, v_v_1051_);
lean_ctor_set(v___x_1652_, 1, v_k_1050_);
lean_ctor_set(v___x_1652_, 0, v___x_1535_);
v___x_1656_ = v___x_1652_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1663_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1663_, 3, v_r_1625_);
lean_ctor_set(v_reuseFailAlloc_1663_, 4, v_r_1625_);
v___x_1656_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
lean_object* v___x_1658_; 
if (v_isShared_1648_ == 0)
{
lean_ctor_set(v___x_1647_, 3, v_r_1625_);
lean_ctor_set(v___x_1647_, 0, v___x_1535_);
v___x_1658_ = v___x_1647_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_k_1644_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v_v_1645_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v_r_1625_);
lean_ctor_set(v_reuseFailAlloc_1662_, 4, v_r_1625_);
v___x_1658_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1660_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v___x_1658_);
lean_ctor_set(v___x_1055_, 3, v___x_1656_);
lean_ctor_set(v___x_1055_, 2, v_v_1650_);
lean_ctor_set(v___x_1055_, 1, v_k_1649_);
lean_ctor_set(v___x_1055_, 0, v___x_1654_);
v___x_1660_ = v___x_1055_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v___x_1654_);
lean_ctor_set(v_reuseFailAlloc_1661_, 1, v_k_1649_);
lean_ctor_set(v_reuseFailAlloc_1661_, 2, v_v_1650_);
lean_ctor_set(v_reuseFailAlloc_1661_, 3, v___x_1656_);
lean_ctor_set(v_reuseFailAlloc_1661_, 4, v___x_1658_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1672_; 
v_r_1672_ = lean_ctor_get(v_r_1053_, 4);
lean_inc(v_r_1672_);
if (!lean_is_scalar(v_r_1672_))
{
lean_object* v_k_1673_; lean_object* v_v_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1685_; 
v_k_1673_ = lean_ctor_get(v_r_1053_, 1);
v_v_1674_ = lean_ctor_get(v_r_1053_, 2);
v_isSharedCheck_1685_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1685_ == 0)
{
lean_object* v_unused_1686_; lean_object* v_unused_1687_; lean_object* v_unused_1688_; 
v_unused_1686_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1686_);
v_unused_1687_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1687_);
v_unused_1688_ = lean_ctor_get(v_r_1053_, 0);
lean_dec(v_unused_1688_);
v___x_1676_ = v_r_1053_;
v_isShared_1677_ = v_isSharedCheck_1685_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_v_1674_);
lean_inc(v_k_1673_);
lean_dec(v_r_1053_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1685_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1678_; lean_object* v___x_1680_; 
v___x_1678_ = lean_unsigned_to_nat(3u);
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 4, v_l_1624_);
lean_ctor_set(v___x_1676_, 2, v_v_1051_);
lean_ctor_set(v___x_1676_, 1, v_k_1050_);
lean_ctor_set(v___x_1676_, 0, v___x_1535_);
v___x_1680_ = v___x_1676_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1684_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1684_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1684_, 3, v_l_1624_);
lean_ctor_set(v_reuseFailAlloc_1684_, 4, v_l_1624_);
v___x_1680_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
lean_object* v___x_1682_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_r_1672_);
lean_ctor_set(v___x_1055_, 3, v___x_1680_);
lean_ctor_set(v___x_1055_, 2, v_v_1674_);
lean_ctor_set(v___x_1055_, 1, v_k_1673_);
lean_ctor_set(v___x_1055_, 0, v___x_1678_);
v___x_1682_ = v___x_1055_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v___x_1678_);
lean_ctor_set(v_reuseFailAlloc_1683_, 1, v_k_1673_);
lean_ctor_set(v_reuseFailAlloc_1683_, 2, v_v_1674_);
lean_ctor_set(v_reuseFailAlloc_1683_, 3, v___x_1680_);
lean_ctor_set(v_reuseFailAlloc_1683_, 4, v_r_1672_);
v___x_1682_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
return v___x_1682_;
}
}
}
}
else
{
lean_object* v_size_1689_; lean_object* v_k_1690_; lean_object* v_v_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1702_; 
v_size_1689_ = lean_ctor_get(v_r_1053_, 0);
v_k_1690_ = lean_ctor_get(v_r_1053_, 1);
v_v_1691_ = lean_ctor_get(v_r_1053_, 2);
v_isSharedCheck_1702_ = !lean_is_exclusive(v_r_1053_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; lean_object* v_unused_1704_; 
v_unused_1703_ = lean_ctor_get(v_r_1053_, 4);
lean_dec(v_unused_1703_);
v_unused_1704_ = lean_ctor_get(v_r_1053_, 3);
lean_dec(v_unused_1704_);
v___x_1693_ = v_r_1053_;
v_isShared_1694_ = v_isSharedCheck_1702_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_v_1691_);
lean_inc(v_k_1690_);
lean_inc(v_size_1689_);
lean_dec(v_r_1053_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1702_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1696_; 
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 3, v_r_1672_);
v___x_1696_ = v___x_1693_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_size_1689_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_k_1690_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_v_1691_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v_r_1672_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v_r_1672_);
v___x_1696_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
lean_object* v___x_1697_; lean_object* v___x_1699_; 
v___x_1697_ = lean_unsigned_to_nat(2u);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v___x_1696_);
lean_ctor_set(v___x_1055_, 3, v_r_1672_);
lean_ctor_set(v___x_1055_, 0, v___x_1697_);
v___x_1699_ = v___x_1055_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1697_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1700_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1700_, 3, v_r_1672_);
lean_ctor_set(v_reuseFailAlloc_1700_, 4, v___x_1696_);
v___x_1699_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
return v___x_1699_;
}
}
}
}
}
}
else
{
lean_object* v___x_1706_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 3, v_r_1053_);
lean_ctor_set(v___x_1055_, 0, v___x_1535_);
v___x_1706_ = v___x_1055_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v_k_1050_);
lean_ctor_set(v_reuseFailAlloc_1707_, 2, v_v_1051_);
lean_ctor_set(v_reuseFailAlloc_1707_, 3, v_r_1053_);
lean_ctor_set(v_reuseFailAlloc_1707_, 4, v_r_1053_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
}
}
}
else
{
return v_t_1049_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg___boxed(lean_object* v_k_1710_, lean_object* v_t_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1710_, v_t_1711_);
lean_dec(v_k_1710_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(lean_object* v_init_1713_, lean_object* v_x_1714_){
_start:
{
if (!lean_is_scalar(v_x_1714_))
{
lean_object* v_v_1715_; lean_object* v_l_1716_; lean_object* v_r_1717_; lean_object* v___x_1718_; lean_object* v_ordered_1719_; lean_object* v_index_1720_; lean_object* v_lin_1721_; lean_object* v_k_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v_i_1726_; lean_object* v___x_1727_; 
v_v_1715_ = lean_ctor_get(v_x_1714_, 2);
lean_inc(v_v_1715_);
v_l_1716_ = lean_ctor_get(v_x_1714_, 3);
lean_inc(v_l_1716_);
v_r_1717_ = lean_ctor_get(v_x_1714_, 4);
lean_inc(v_r_1717_);
lean_dec_ref_known(v_x_1714_, 5);
v___x_1718_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_init_1713_, v_r_1717_);
v_ordered_1719_ = lean_ctor_get(v___x_1718_, 0);
v_index_1720_ = lean_ctor_get(v___x_1718_, 1);
v_lin_1721_ = lean_ctor_get(v_v_1715_, 0);
v_k_1722_ = lean_ctor_get(v_v_1715_, 1);
v___x_1723_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1724_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_ordered_1719_, v___x_1723_);
v___x_1725_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v_i_1726_ = lean_int_sub(v___x_1724_, v___x_1725_);
lean_dec(v___x_1724_);
lean_inc_ref(v___x_1718_);
v___x_1727_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v___x_1718_, v_lin_1721_);
if (lean_obj_tag(v___x_1727_) == 1)
{
lean_object* v___x_1729_; uint8_t v_isShared_1730_; uint8_t v_isSharedCheck_1744_; 
lean_inc_ref(v_index_1720_);
lean_inc(v_ordered_1719_);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1718_);
if (v_isSharedCheck_1744_ == 0)
{
lean_object* v_unused_1745_; lean_object* v_unused_1746_; 
v_unused_1745_ = lean_ctor_get(v___x_1718_, 1);
lean_dec(v_unused_1745_);
v_unused_1746_ = lean_ctor_get(v___x_1718_, 0);
lean_dec(v_unused_1746_);
v___x_1729_ = v___x_1718_;
v_isShared_1730_ = v_isSharedCheck_1744_;
goto v_resetjp_1728_;
}
else
{
lean_dec(v___x_1718_);
v___x_1729_ = lean_box(0);
v_isShared_1730_ = v_isSharedCheck_1744_;
goto v_resetjp_1728_;
}
v_resetjp_1728_:
{
lean_object* v_val_1731_; lean_object* v_snd_1732_; lean_object* v_fst_1733_; lean_object* v_k_1734_; lean_object* v___x_1735_; lean_object* v___x_1737_; 
v_val_1731_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_val_1731_);
lean_dec_ref_known(v___x_1727_, 1);
v_snd_1732_ = lean_ctor_get(v_val_1731_, 1);
lean_inc(v_snd_1732_);
v_fst_1733_ = lean_ctor_get(v_val_1731_, 0);
lean_inc(v_fst_1733_);
lean_dec(v_val_1731_);
v_k_1734_ = lean_ctor_get(v_snd_1732_, 1);
v___x_1735_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_fst_1733_, v_ordered_1719_);
lean_dec(v_fst_1733_);
if (v_isShared_1730_ == 0)
{
lean_ctor_set(v___x_1729_, 0, v___x_1735_);
v___x_1737_ = v___x_1729_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v___x_1735_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v_index_1720_);
v___x_1737_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
uint8_t v___x_1738_; 
v___x_1738_ = lean_int_dec_lt(v_k_1722_, v_k_1734_);
if (v___x_1738_ == 0)
{
lean_object* v___x_1739_; 
lean_dec(v_snd_1732_);
v___x_1739_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1737_, v_i_1726_, v_v_1715_);
v_init_1713_ = v___x_1739_;
v_x_1714_ = v_l_1716_;
goto _start;
}
else
{
lean_object* v___x_1741_; 
lean_dec(v_v_1715_);
v___x_1741_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1737_, v_i_1726_, v_snd_1732_);
v_init_1713_ = v___x_1741_;
v_x_1714_ = v_l_1716_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1747_; 
lean_dec(v___x_1727_);
v___x_1747_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1718_, v_i_1726_, v_v_1715_);
v_init_1713_ = v___x_1747_;
v_x_1714_ = v_l_1716_;
goto _start;
}
}
else
{
return v_init_1713_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds(lean_object* v_as_1749_, lean_object* v_bs_1750_){
_start:
{
lean_object* v_ordered_1751_; 
v_ordered_1751_ = lean_ctor_get(v_as_1749_, 0);
if (!lean_is_scalar(v_ordered_1751_))
{
lean_object* v_ordered_1752_; 
v_ordered_1752_ = lean_ctor_get(v_bs_1750_, 0);
if (!lean_is_scalar(v_ordered_1752_))
{
lean_object* v_size_1753_; lean_object* v_size_1754_; uint8_t v___x_1755_; 
v_size_1753_ = lean_ctor_get(v_ordered_1751_, 0);
v_size_1754_ = lean_ctor_get(v_ordered_1752_, 0);
v___x_1755_ = lean_nat_dec_le(v_size_1754_, v_size_1753_);
if (v___x_1755_ == 0)
{
lean_object* v___x_1756_; 
lean_inc_ref(v_ordered_1751_);
lean_dec_ref(v_as_1749_);
v___x_1756_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_bs_1750_, v_ordered_1751_);
return v___x_1756_;
}
else
{
lean_object* v___x_1757_; 
lean_inc_ref(v_ordered_1752_);
lean_dec_ref(v_bs_1750_);
v___x_1757_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_as_1749_, v_ordered_1752_);
return v___x_1757_;
}
}
else
{
lean_dec_ref(v_bs_1750_);
return v_as_1749_;
}
}
else
{
lean_dec_ref(v_as_1749_);
return v_bs_1750_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(lean_object* v_00_u03b2_1758_, lean_object* v_k_1759_, lean_object* v_t_1760_, lean_object* v_h_1761_){
_start:
{
lean_object* v___x_1762_; 
v___x_1762_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1759_, v_t_1760_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___boxed(lean_object* v_00_u03b2_1763_, lean_object* v_k_1764_, lean_object* v_t_1765_, lean_object* v_h_1766_){
_start:
{
lean_object* v_res_1767_; 
v_res_1767_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(v_00_u03b2_1763_, v_k_1764_, v_t_1765_, v_h_1766_);
lean_dec(v_k_1764_);
return v_res_1767_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3(lean_object* v_init_1768_, lean_object* v_t_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1768_, v_t_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(lean_object* v_snd_1771_, lean_object* v_bs_1772_, lean_object* v_as_1773_, lean_object* v_init_1774_, lean_object* v_x_1775_){
_start:
{
if (!lean_is_scalar(v_x_1775_))
{
lean_object* v_k_1776_; lean_object* v_v_1777_; lean_object* v_l_1778_; lean_object* v_r_1779_; lean_object* v___x_1780_; lean_object* v_a_1781_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v_lin_1787_; lean_object* v_k_1788_; lean_object* v___x_1789_; 
v_k_1776_ = lean_ctor_get(v_x_1775_, 1);
lean_inc(v_k_1776_);
v_v_1777_ = lean_ctor_get(v_x_1775_, 2);
lean_inc(v_v_1777_);
v_l_1778_ = lean_ctor_get(v_x_1775_, 3);
lean_inc(v_l_1778_);
v_r_1779_ = lean_ctor_get(v_x_1775_, 4);
lean_inc(v_r_1779_);
lean_dec_ref_known(v_x_1775_, 5);
lean_inc_ref_n(v_snd_1771_, 2);
v___x_1780_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1771_, v_bs_1772_, v_as_1773_, v_init_1774_, v_l_1778_);
v_a_1781_ = lean_ctor_get(v___x_1780_, 0);
lean_inc(v_a_1781_);
lean_dec_ref(v___x_1780_);
v_lin_1787_ = lean_ctor_get(v_v_1777_, 0);
v_k_1788_ = lean_ctor_get(v_v_1777_, 1);
v___x_1789_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_snd_1771_, v_lin_1787_);
if (lean_obj_tag(v___x_1789_) == 1)
{
lean_object* v_val_1790_; lean_object* v_fst_1791_; lean_object* v_snd_1792_; lean_object* v___y_1794_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1802_; lean_object* v_ordered_1806_; 
v_val_1790_ = lean_ctor_get(v___x_1789_, 0);
lean_inc(v_val_1790_);
lean_dec_ref_known(v___x_1789_, 1);
v_fst_1791_ = lean_ctor_get(v_val_1790_, 0);
lean_inc(v_fst_1791_);
v_snd_1792_ = lean_ctor_get(v_val_1790_, 1);
lean_inc(v_snd_1792_);
lean_dec(v_val_1790_);
v_ordered_1806_ = lean_ctor_get(v_as_1773_, 0);
if (!lean_is_scalar(v_ordered_1806_))
{
lean_object* v_size_1807_; 
v_size_1807_ = lean_ctor_get(v_ordered_1806_, 0);
v___y_1802_ = v_size_1807_;
goto v___jp_1801_;
}
else
{
lean_object* v___x_1808_; 
v___x_1808_ = lean_unsigned_to_nat(0u);
v___y_1802_ = v___x_1808_;
goto v___jp_1801_;
}
v___jp_1793_:
{
lean_object* v_k_1795_; uint8_t v___x_1796_; 
v_k_1795_ = lean_ctor_get(v_snd_1792_, 1);
v___x_1796_ = lean_int_dec_le(v_k_1788_, v_k_1795_);
if (v___x_1796_ == 0)
{
lean_dec(v_v_1777_);
v___y_1783_ = v___y_1794_;
v___y_1784_ = v_snd_1792_;
goto v___jp_1782_;
}
else
{
lean_dec(v_snd_1792_);
v___y_1783_ = v___y_1794_;
v___y_1784_ = v_v_1777_;
goto v___jp_1782_;
}
}
v___jp_1797_:
{
uint8_t v___x_1800_; 
v___x_1800_ = lean_nat_dec_le(v___y_1798_, v___y_1799_);
if (v___x_1800_ == 0)
{
lean_dec(v_k_1776_);
v___y_1794_ = v_fst_1791_;
goto v___jp_1793_;
}
else
{
lean_dec(v_fst_1791_);
v___y_1794_ = v_k_1776_;
goto v___jp_1793_;
}
}
v___jp_1801_:
{
lean_object* v_ordered_1803_; 
v_ordered_1803_ = lean_ctor_get(v_bs_1772_, 0);
if (!lean_is_scalar(v_ordered_1803_))
{
lean_object* v_size_1804_; 
v_size_1804_ = lean_ctor_get(v_ordered_1803_, 0);
v___y_1798_ = v___y_1802_;
v___y_1799_ = v_size_1804_;
goto v___jp_1797_;
}
else
{
lean_object* v___x_1805_; 
v___x_1805_ = lean_unsigned_to_nat(0u);
v___y_1798_ = v___y_1802_;
v___y_1799_ = v___x_1805_;
goto v___jp_1797_;
}
}
}
else
{
lean_dec(v___x_1789_);
lean_dec(v_v_1777_);
lean_dec(v_k_1776_);
v_init_1774_ = v_a_1781_;
v_x_1775_ = v_r_1779_;
goto _start;
}
v___jp_1782_:
{
lean_object* v___x_1785_; 
v___x_1785_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_a_1781_, v___y_1783_, v___y_1784_);
v_init_1774_ = v___x_1785_;
v_x_1775_ = v_r_1779_;
goto _start;
}
}
else
{
lean_object* v___x_1810_; 
lean_dec_ref(v_snd_1771_);
v___x_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1810_, 0, v_init_1774_);
return v___x_1810_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0___boxed(lean_object* v_snd_1811_, lean_object* v_bs_1812_, lean_object* v_as_1813_, lean_object* v_init_1814_, lean_object* v_x_1815_){
_start:
{
lean_object* v_res_1816_; 
v_res_1816_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1811_, v_bs_1812_, v_as_1813_, v_init_1814_, v_x_1815_);
lean_dec_ref(v_as_1813_);
lean_dec_ref(v_bs_1812_);
return v_res_1816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds(lean_object* v_as_1817_, lean_object* v_bs_1818_){
_start:
{
lean_object* v_ordered_1820_; lean_object* v_snd_1821_; lean_object* v_ordered_1825_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1832_; 
v_ordered_1825_ = lean_ctor_get(v_as_1817_, 0);
if (!lean_is_scalar(v_ordered_1825_))
{
lean_object* v_size_1836_; 
v_size_1836_ = lean_ctor_get(v_ordered_1825_, 0);
lean_inc(v_size_1836_);
v___y_1832_ = v_size_1836_;
goto v___jp_1831_;
}
else
{
lean_object* v___x_1837_; 
v___x_1837_ = lean_unsigned_to_nat(0u);
v___y_1832_ = v___x_1837_;
goto v___jp_1831_;
}
v___jp_1819_:
{
lean_object* v_result_1822_; lean_object* v___x_1823_; lean_object* v_a_1824_; 
v_result_1822_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_1823_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1821_, v_bs_1818_, v_as_1817_, v_result_1822_, v_ordered_1820_);
lean_dec_ref(v_as_1817_);
lean_dec_ref(v_bs_1818_);
v_a_1824_ = lean_ctor_get(v___x_1823_, 0);
lean_inc(v_a_1824_);
lean_dec_ref(v___x_1823_);
return v_a_1824_;
}
v___jp_1826_:
{
uint8_t v___x_1829_; 
v___x_1829_ = lean_nat_dec_le(v___y_1827_, v___y_1828_);
lean_dec(v___y_1828_);
lean_dec(v___y_1827_);
if (v___x_1829_ == 0)
{
lean_object* v_ordered_1830_; 
v_ordered_1830_ = lean_ctor_get(v_bs_1818_, 0);
lean_inc_ref(v_as_1817_);
lean_inc(v_ordered_1830_);
v_ordered_1820_ = v_ordered_1830_;
v_snd_1821_ = v_as_1817_;
goto v___jp_1819_;
}
else
{
lean_inc_ref(v_bs_1818_);
lean_inc(v_ordered_1825_);
v_ordered_1820_ = v_ordered_1825_;
v_snd_1821_ = v_bs_1818_;
goto v___jp_1819_;
}
}
v___jp_1831_:
{
lean_object* v_ordered_1833_; 
v_ordered_1833_ = lean_ctor_get(v_bs_1818_, 0);
if (!lean_is_scalar(v_ordered_1833_))
{
lean_object* v_size_1834_; 
v_size_1834_ = lean_ctor_get(v_ordered_1833_, 0);
lean_inc(v_size_1834_);
v___y_1827_ = v___y_1832_;
v___y_1828_ = v_size_1834_;
goto v___jp_1826_;
}
else
{
lean_object* v___x_1835_; 
v___x_1835_ = lean_unsigned_to_nat(0u);
v___y_1827_ = v___y_1832_;
v___y_1828_ = v___x_1835_;
goto v___jp_1826_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(lean_object* v_a_1838_, lean_object* v_x_1839_){
_start:
{
if (!lean_is_scalar(v_x_1839_))
{
lean_object* v_key_1841_; lean_object* v_value_1842_; lean_object* v_tail_1843_; size_t v___x_1844_; size_t v___x_1845_; uint8_t v___x_1846_; 
v_key_1841_ = lean_ctor_get(v_x_1839_, 0);
v_value_1842_ = lean_ctor_get(v_x_1839_, 1);
v_tail_1843_ = lean_ctor_get(v_x_1839_, 2);
v___x_1844_ = lean_ptr_addr(v_key_1841_);
v___x_1845_ = lean_ptr_addr(v_a_1838_);
v___x_1846_ = lean_usize_dec_eq(v___x_1844_, v___x_1845_);
if (v___x_1846_ == 0)
{
v_x_1839_ = v_tail_1843_;
goto _start;
}
else
{
lean_object* v___x_1848_; 
lean_inc(v_value_1842_);
v___x_1848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1848_, 0, v_value_1842_);
return v___x_1848_;
}
}
else
{
lean_object* v___x_1840_; 
v___x_1840_ = lean_box(0);
return v___x_1840_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg___boxed(lean_object* v_a_1849_, lean_object* v_x_1850_){
_start:
{
lean_object* v_res_1851_; 
v_res_1851_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1849_, v_x_1850_);
lean_dec(v_x_1850_);
lean_dec_ref(v_a_1849_);
return v_res_1851_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(lean_object* v_x_1852_, lean_object* v_x_1853_){
_start:
{
if (!lean_is_scalar(v_x_1853_))
{
lean_object* v_key_1854_; lean_object* v_value_1855_; lean_object* v_tail_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1882_; 
v_key_1854_ = lean_ctor_get(v_x_1853_, 0);
v_value_1855_ = lean_ctor_get(v_x_1853_, 1);
v_tail_1856_ = lean_ctor_get(v_x_1853_, 2);
v_isSharedCheck_1882_ = !lean_is_exclusive(v_x_1853_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1858_ = v_x_1853_;
v_isShared_1859_ = v_isSharedCheck_1882_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_tail_1856_);
lean_inc(v_value_1855_);
lean_inc(v_key_1854_);
lean_dec(v_x_1853_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1882_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
lean_object* v___x_1860_; size_t v___x_1861_; size_t v___x_1862_; size_t v___x_1863_; uint64_t v___x_1864_; uint64_t v___x_1865_; uint64_t v___x_1866_; uint64_t v_fold_1867_; uint64_t v___x_1868_; uint64_t v___x_1869_; uint64_t v___x_1870_; size_t v___x_1871_; size_t v___x_1872_; size_t v___x_1873_; size_t v___x_1874_; size_t v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1878_; 
v___x_1860_ = lean_array_get_size(v_x_1852_);
v___x_1861_ = lean_ptr_addr(v_key_1854_);
v___x_1862_ = ((size_t)3ULL);
v___x_1863_ = lean_usize_shift_right(v___x_1861_, v___x_1862_);
v___x_1864_ = lean_usize_to_uint64(v___x_1863_);
v___x_1865_ = 32ULL;
v___x_1866_ = lean_uint64_shift_right(v___x_1864_, v___x_1865_);
v_fold_1867_ = lean_uint64_xor(v___x_1864_, v___x_1866_);
v___x_1868_ = 16ULL;
v___x_1869_ = lean_uint64_shift_right(v_fold_1867_, v___x_1868_);
v___x_1870_ = lean_uint64_xor(v_fold_1867_, v___x_1869_);
v___x_1871_ = lean_uint64_to_usize(v___x_1870_);
v___x_1872_ = lean_usize_of_nat(v___x_1860_);
v___x_1873_ = ((size_t)1ULL);
v___x_1874_ = lean_usize_sub(v___x_1872_, v___x_1873_);
v___x_1875_ = lean_usize_land(v___x_1871_, v___x_1874_);
v___x_1876_ = lean_array_uget_borrowed(v_x_1852_, v___x_1875_);
lean_inc(v___x_1876_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 2, v___x_1876_);
v___x_1878_ = v___x_1858_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_key_1854_);
lean_ctor_set(v_reuseFailAlloc_1881_, 1, v_value_1855_);
lean_ctor_set(v_reuseFailAlloc_1881_, 2, v___x_1876_);
v___x_1878_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
lean_object* v___x_1879_; 
v___x_1879_ = lean_array_uset(v_x_1852_, v___x_1875_, v___x_1878_);
v_x_1852_ = v___x_1879_;
v_x_1853_ = v_tail_1856_;
goto _start;
}
}
}
else
{
return v_x_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(lean_object* v_i_1883_, lean_object* v_source_1884_, lean_object* v_target_1885_){
_start:
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = lean_array_get_size(v_source_1884_);
v___x_1887_ = lean_nat_dec_lt(v_i_1883_, v___x_1886_);
if (v___x_1887_ == 0)
{
lean_dec_ref(v_source_1884_);
lean_dec(v_i_1883_);
return v_target_1885_;
}
else
{
lean_object* v_xs_1888_; lean_object* v_es_1889_; lean_object* v___x_1890_; lean_object* v_source_1891_; lean_object* v_target_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
v_xs_1888_ = lean_ensure_exclusive_array(v_source_1884_);
v_es_1889_ = lean_array_fget_borrowed(v_xs_1888_, v_i_1883_);
v___x_1890_ = lean_box(0);
v_source_1891_ = lean_array_fset_exclusive_no_dec(v_xs_1888_, v_i_1883_, v___x_1890_);
v_target_1892_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_target_1885_, v_es_1889_);
v___x_1893_ = lean_unsigned_to_nat(1u);
v___x_1894_ = lean_nat_add(v_i_1883_, v___x_1893_);
lean_dec(v_i_1883_);
v_i_1883_ = v___x_1894_;
v_source_1884_ = v_source_1891_;
v_target_1885_ = v_target_1892_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(lean_object* v_data_1896_){
_start:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v_nbuckets_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1897_ = lean_array_get_size(v_data_1896_);
v___x_1898_ = lean_unsigned_to_nat(2u);
v_nbuckets_1899_ = lean_nat_mul(v___x_1897_, v___x_1898_);
v___x_1900_ = lean_unsigned_to_nat(0u);
v___x_1901_ = lean_box(0);
v___x_1902_ = lean_mk_array(v_nbuckets_1899_, v___x_1901_);
v___x_1903_ = lean_array_propagate_mark(v_data_1896_, v___x_1902_);
v___x_1904_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(v___x_1900_, v_data_1896_, v___x_1903_);
return v___x_1904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(lean_object* v_e_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_){
_start:
{
lean_object* v___x_1914_; 
v___x_1914_ = l_Lean_Meta_Sym_shareCommon(v_e_1905_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_);
if (lean_ptr_tag(v___x_1914_) == 0)
{
lean_object* v_a_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1980_; 
v_a_1915_ = lean_ctor_get(v___x_1914_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___x_1914_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1917_ = v___x_1914_;
v_isShared_1918_ = v_isSharedCheck_1980_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_a_1915_);
lean_dec(v___x_1914_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1980_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1919_; lean_object* v_vars_1920_; lean_object* v_directions_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1979_; 
v___x_1919_ = lean_st_ref_take(v_a_1906_);
v_vars_1920_ = lean_ctor_get(v___x_1919_, 0);
v_directions_1921_ = lean_ctor_get(v___x_1919_, 1);
v_isSharedCheck_1979_ = !lean_is_exclusive(v___x_1919_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1923_ = v___x_1919_;
v_isShared_1924_ = v_isSharedCheck_1979_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_directions_1921_);
lean_inc(v_vars_1920_);
lean_dec(v___x_1919_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1979_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v_size_1935_; lean_object* v_buckets_1936_; lean_object* v___x_1937_; size_t v___x_1938_; size_t v___x_1939_; size_t v___x_1940_; uint64_t v___x_1941_; uint64_t v___x_1942_; uint64_t v___x_1943_; uint64_t v_fold_1944_; uint64_t v___x_1945_; uint64_t v___x_1946_; uint64_t v___x_1947_; size_t v___x_1948_; size_t v___x_1949_; size_t v___x_1950_; size_t v___x_1951_; size_t v___x_1952_; lean_object* v_bkt_1953_; lean_object* v___x_1954_; 
v_size_1935_ = lean_ctor_get(v_vars_1920_, 0);
v_buckets_1936_ = lean_ctor_get(v_vars_1920_, 1);
v___x_1937_ = lean_array_get_size(v_buckets_1936_);
v___x_1938_ = lean_ptr_addr(v_a_1915_);
v___x_1939_ = ((size_t)3ULL);
v___x_1940_ = lean_usize_shift_right(v___x_1938_, v___x_1939_);
v___x_1941_ = lean_usize_to_uint64(v___x_1940_);
v___x_1942_ = 32ULL;
v___x_1943_ = lean_uint64_shift_right(v___x_1941_, v___x_1942_);
v_fold_1944_ = lean_uint64_xor(v___x_1941_, v___x_1943_);
v___x_1945_ = 16ULL;
v___x_1946_ = lean_uint64_shift_right(v_fold_1944_, v___x_1945_);
v___x_1947_ = lean_uint64_xor(v_fold_1944_, v___x_1946_);
v___x_1948_ = lean_uint64_to_usize(v___x_1947_);
v___x_1949_ = lean_usize_of_nat(v___x_1937_);
v___x_1950_ = ((size_t)1ULL);
v___x_1951_ = lean_usize_sub(v___x_1949_, v___x_1950_);
v___x_1952_ = lean_usize_land(v___x_1948_, v___x_1951_);
v_bkt_1953_ = lean_array_uget_borrowed(v_buckets_1936_, v___x_1952_);
v___x_1954_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1915_, v_bkt_1953_);
if (!lean_is_scalar(v___x_1954_))
{
lean_object* v_val_1978_; 
lean_dec(v_a_1915_);
v_val_1978_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_val_1978_);
lean_dec_ref_known(v___x_1954_, 1);
v___y_1926_ = v_vars_1920_;
v___y_1927_ = v_val_1978_;
goto v___jp_1925_;
}
else
{
lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1975_; 
lean_inc_ref(v_buckets_1936_);
lean_inc(v_size_1935_);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_vars_1920_);
if (v_isSharedCheck_1975_ == 0)
{
lean_object* v_unused_1976_; lean_object* v_unused_1977_; 
v_unused_1976_ = lean_ctor_get(v_vars_1920_, 1);
lean_dec(v_unused_1976_);
v_unused_1977_ = lean_ctor_get(v_vars_1920_, 0);
lean_dec(v_unused_1977_);
v___x_1956_ = v_vars_1920_;
v_isShared_1957_ = v_isSharedCheck_1975_;
goto v_resetjp_1955_;
}
else
{
lean_dec(v_vars_1920_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1975_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1958_; lean_object* v_size_x27_1959_; lean_object* v___x_1960_; lean_object* v_buckets_x27_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; uint8_t v___x_1967_; 
v___x_1958_ = lean_unsigned_to_nat(1u);
v_size_x27_1959_ = lean_nat_add(v_size_1935_, v___x_1958_);
lean_inc(v_bkt_1953_);
lean_inc(v_size_1935_);
v___x_1960_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1960_, 0, v_a_1915_);
lean_ctor_set(v___x_1960_, 1, v_size_1935_);
lean_ctor_set(v___x_1960_, 2, v_bkt_1953_);
v_buckets_x27_1961_ = lean_array_uset(v_buckets_1936_, v___x_1952_, v___x_1960_);
v___x_1962_ = lean_unsigned_to_nat(4u);
v___x_1963_ = lean_nat_mul(v_size_x27_1959_, v___x_1962_);
v___x_1964_ = lean_unsigned_to_nat(3u);
v___x_1965_ = lean_nat_div(v___x_1963_, v___x_1964_);
lean_dec(v___x_1963_);
v___x_1966_ = lean_array_get_size(v_buckets_x27_1961_);
v___x_1967_ = lean_nat_dec_le(v___x_1965_, v___x_1966_);
lean_dec(v___x_1965_);
if (v___x_1967_ == 0)
{
lean_object* v_val_1968_; lean_object* v___x_1970_; 
v_val_1968_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(v_buckets_x27_1961_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 1, v_val_1968_);
lean_ctor_set(v___x_1956_, 0, v_size_x27_1959_);
v___x_1970_ = v___x_1956_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v_size_x27_1959_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v_val_1968_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
v___y_1926_ = v___x_1970_;
v___y_1927_ = v_size_1935_;
goto v___jp_1925_;
}
}
else
{
lean_object* v___x_1973_; 
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 1, v_buckets_x27_1961_);
lean_ctor_set(v___x_1956_, 0, v_size_x27_1959_);
v___x_1973_ = v___x_1956_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_size_x27_1959_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_buckets_x27_1961_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
v___y_1926_ = v___x_1973_;
v___y_1927_ = v_size_1935_;
goto v___jp_1925_;
}
}
}
}
v___jp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v___y_1926_);
v___x_1929_ = v___x_1923_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___y_1926_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_directions_1921_);
v___x_1929_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_object* v___x_1930_; lean_object* v___x_1932_; 
v___x_1930_ = lean_st_ref_put(v_a_1906_, v___x_1929_);
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 0, v___y_1927_);
v___x_1932_ = v___x_1917_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___y_1927_);
v___x_1932_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return v___x_1932_;
}
}
}
}
}
}
else
{
lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_1988_; 
v_a_1981_ = lean_ctor_get(v___x_1914_, 0);
v_isSharedCheck_1988_ = !lean_is_exclusive(v___x_1914_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1983_ = v___x_1914_;
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_dec(v___x_1914_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v___x_1986_; 
if (v_isShared_1984_ == 0)
{
v___x_1986_ = v___x_1983_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_a_1981_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg___boxed(lean_object* v_e_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v_res_1998_; 
v_res_1998_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
lean_dec(v_a_1990_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(lean_object* v_e_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v___x_2012_; 
v___x_2012_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_1999_, v_a_2000_, v_a_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_, v_a_2010_);
return v___x_2012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___boxed(lean_object* v_e_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(v_e_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_);
lean_dec(v_a_2024_);
lean_dec_ref(v_a_2023_);
lean_dec(v_a_2022_);
lean_dec_ref(v_a_2021_);
lean_dec(v_a_2020_);
lean_dec_ref(v_a_2019_);
lean_dec(v_a_2018_);
lean_dec_ref(v_a_2017_);
lean_dec(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec(v_a_2014_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(lean_object* v_00_u03b2_2027_, lean_object* v_a_2028_, lean_object* v_x_2029_){
_start:
{
lean_object* v___x_2030_; 
v___x_2030_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_2028_, v_x_2029_);
return v___x_2030_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___boxed(lean_object* v_00_u03b2_2031_, lean_object* v_a_2032_, lean_object* v_x_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(v_00_u03b2_2031_, v_a_2032_, v_x_2033_);
lean_dec(v_x_2033_);
lean_dec_ref(v_a_2032_);
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1(lean_object* v_00_u03b2_2035_, lean_object* v_data_2036_){
_start:
{
lean_object* v___x_2037_; 
v___x_2037_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(v_data_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1(lean_object* v_00_u03b2_2038_, lean_object* v_i_2039_, lean_object* v_source_2040_, lean_object* v_target_2041_){
_start:
{
lean_object* v___x_2042_; 
v___x_2042_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(v_i_2039_, v_source_2040_, v_target_2041_);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2043_, lean_object* v_x_2044_, lean_object* v_x_2045_){
_start:
{
lean_object* v___x_2046_; 
v___x_2046_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_x_2044_, v_x_2045_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(lean_object* v_x_2047_, lean_object* v_x_2048_){
_start:
{
if (!lean_is_scalar(v_x_2048_))
{
lean_object* v_key_2049_; lean_object* v_value_2050_; lean_object* v_tail_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2074_; 
v_key_2049_ = lean_ctor_get(v_x_2048_, 0);
v_value_2050_ = lean_ctor_get(v_x_2048_, 1);
v_tail_2051_ = lean_ctor_get(v_x_2048_, 2);
v_isSharedCheck_2074_ = !lean_is_exclusive(v_x_2048_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2053_ = v_x_2048_;
v_isShared_2054_ = v_isSharedCheck_2074_;
goto v_resetjp_2052_;
}
else
{
lean_inc(v_tail_2051_);
lean_inc(v_value_2050_);
lean_inc(v_key_2049_);
lean_dec(v_x_2048_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2074_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
lean_object* v___x_2055_; uint64_t v___x_2056_; uint64_t v___x_2057_; uint64_t v___x_2058_; uint64_t v_fold_2059_; uint64_t v___x_2060_; uint64_t v___x_2061_; uint64_t v___x_2062_; size_t v___x_2063_; size_t v___x_2064_; size_t v___x_2065_; size_t v___x_2066_; size_t v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2070_; 
v___x_2055_ = lean_array_get_size(v_x_2047_);
v___x_2056_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_key_2049_);
v___x_2057_ = 32ULL;
v___x_2058_ = lean_uint64_shift_right(v___x_2056_, v___x_2057_);
v_fold_2059_ = lean_uint64_xor(v___x_2056_, v___x_2058_);
v___x_2060_ = 16ULL;
v___x_2061_ = lean_uint64_shift_right(v_fold_2059_, v___x_2060_);
v___x_2062_ = lean_uint64_xor(v_fold_2059_, v___x_2061_);
v___x_2063_ = lean_uint64_to_usize(v___x_2062_);
v___x_2064_ = lean_usize_of_nat(v___x_2055_);
v___x_2065_ = ((size_t)1ULL);
v___x_2066_ = lean_usize_sub(v___x_2064_, v___x_2065_);
v___x_2067_ = lean_usize_land(v___x_2063_, v___x_2066_);
v___x_2068_ = lean_array_uget_borrowed(v_x_2047_, v___x_2067_);
lean_inc(v___x_2068_);
if (v_isShared_2054_ == 0)
{
lean_ctor_set(v___x_2053_, 2, v___x_2068_);
v___x_2070_ = v___x_2053_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v_key_2049_);
lean_ctor_set(v_reuseFailAlloc_2073_, 1, v_value_2050_);
lean_ctor_set(v_reuseFailAlloc_2073_, 2, v___x_2068_);
v___x_2070_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
lean_object* v___x_2071_; 
v___x_2071_ = lean_array_uset(v_x_2047_, v___x_2067_, v___x_2070_);
v_x_2047_ = v___x_2071_;
v_x_2048_ = v_tail_2051_;
goto _start;
}
}
}
else
{
return v_x_2047_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(lean_object* v_i_2075_, lean_object* v_source_2076_, lean_object* v_target_2077_){
_start:
{
lean_object* v___x_2078_; uint8_t v___x_2079_; 
v___x_2078_ = lean_array_get_size(v_source_2076_);
v___x_2079_ = lean_nat_dec_lt(v_i_2075_, v___x_2078_);
if (v___x_2079_ == 0)
{
lean_dec_ref(v_source_2076_);
lean_dec(v_i_2075_);
return v_target_2077_;
}
else
{
lean_object* v_xs_2080_; lean_object* v_es_2081_; lean_object* v___x_2082_; lean_object* v_source_2083_; lean_object* v_target_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
v_xs_2080_ = lean_ensure_exclusive_array(v_source_2076_);
v_es_2081_ = lean_array_fget_borrowed(v_xs_2080_, v_i_2075_);
v___x_2082_ = lean_box(0);
v_source_2083_ = lean_array_fset_exclusive_no_dec(v_xs_2080_, v_i_2075_, v___x_2082_);
v_target_2084_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_target_2077_, v_es_2081_);
v___x_2085_ = lean_unsigned_to_nat(1u);
v___x_2086_ = lean_nat_add(v_i_2075_, v___x_2085_);
lean_dec(v_i_2075_);
v_i_2075_ = v___x_2086_;
v_source_2076_ = v_source_2083_;
v_target_2077_ = v_target_2084_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(lean_object* v_data_2088_){
_start:
{
lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v_nbuckets_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v___x_2089_ = lean_array_get_size(v_data_2088_);
v___x_2090_ = lean_unsigned_to_nat(2u);
v_nbuckets_2091_ = lean_nat_mul(v___x_2089_, v___x_2090_);
v___x_2092_ = lean_unsigned_to_nat(0u);
v___x_2093_ = lean_box(0);
v___x_2094_ = lean_mk_array(v_nbuckets_2091_, v___x_2093_);
v___x_2095_ = lean_array_propagate_mark(v_data_2088_, v___x_2094_);
v___x_2096_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v___x_2092_, v_data_2088_, v___x_2095_);
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(lean_object* v_a_2097_, lean_object* v_x_2098_){
_start:
{
if (!lean_is_scalar(v_x_2098_))
{
lean_object* v_key_2100_; lean_object* v_value_2101_; lean_object* v_tail_2102_; uint8_t v___x_2103_; 
v_key_2100_ = lean_ctor_get(v_x_2098_, 0);
v_value_2101_ = lean_ctor_get(v_x_2098_, 1);
v_tail_2102_ = lean_ctor_get(v_x_2098_, 2);
v___x_2103_ = l_Int_Internal_Linear_instBEqPoly_beq(v_key_2100_, v_a_2097_);
if (v___x_2103_ == 0)
{
v_x_2098_ = v_tail_2102_;
goto _start;
}
else
{
lean_object* v___x_2105_; 
lean_inc(v_value_2101_);
v___x_2105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2105_, 0, v_value_2101_);
return v___x_2105_;
}
}
else
{
lean_object* v___x_2099_; 
v___x_2099_ = lean_box(0);
return v___x_2099_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg___boxed(lean_object* v_a_2106_, lean_object* v_x_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2106_, v_x_2107_);
lean_dec(v_x_2107_);
lean_dec_ref(v_a_2106_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(lean_object* v_lin_2109_, lean_object* v_a_2110_){
_start:
{
lean_object* v___x_2112_; lean_object* v_vars_2113_; lean_object* v_directions_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2167_; 
v___x_2112_ = lean_st_ref_take(v_a_2110_);
v_vars_2113_ = lean_ctor_get(v___x_2112_, 0);
v_directions_2114_ = lean_ctor_get(v___x_2112_, 1);
v_isSharedCheck_2167_ = !lean_is_exclusive(v___x_2112_);
if (v_isSharedCheck_2167_ == 0)
{
v___x_2116_ = v___x_2112_;
v_isShared_2117_ = v_isSharedCheck_2167_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_directions_2114_);
lean_inc(v_vars_2113_);
lean_dec(v___x_2112_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2167_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v_size_2126_; lean_object* v_buckets_2127_; lean_object* v___x_2128_; uint64_t v___x_2129_; uint64_t v___x_2130_; uint64_t v___x_2131_; uint64_t v_fold_2132_; uint64_t v___x_2133_; uint64_t v___x_2134_; uint64_t v___x_2135_; size_t v___x_2136_; size_t v___x_2137_; size_t v___x_2138_; size_t v___x_2139_; size_t v___x_2140_; lean_object* v_bkt_2141_; lean_object* v___x_2142_; 
v_size_2126_ = lean_ctor_get(v_directions_2114_, 0);
v_buckets_2127_ = lean_ctor_get(v_directions_2114_, 1);
v___x_2128_ = lean_array_get_size(v_buckets_2127_);
v___x_2129_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_lin_2109_);
v___x_2130_ = 32ULL;
v___x_2131_ = lean_uint64_shift_right(v___x_2129_, v___x_2130_);
v_fold_2132_ = lean_uint64_xor(v___x_2129_, v___x_2131_);
v___x_2133_ = 16ULL;
v___x_2134_ = lean_uint64_shift_right(v_fold_2132_, v___x_2133_);
v___x_2135_ = lean_uint64_xor(v_fold_2132_, v___x_2134_);
v___x_2136_ = lean_uint64_to_usize(v___x_2135_);
v___x_2137_ = lean_usize_of_nat(v___x_2128_);
v___x_2138_ = ((size_t)1ULL);
v___x_2139_ = lean_usize_sub(v___x_2137_, v___x_2138_);
v___x_2140_ = lean_usize_land(v___x_2136_, v___x_2139_);
v_bkt_2141_ = lean_array_uget_borrowed(v_buckets_2127_, v___x_2140_);
v___x_2142_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_lin_2109_, v_bkt_2141_);
if (!lean_is_scalar(v___x_2142_))
{
lean_object* v_val_2166_; 
lean_dec_ref(v_lin_2109_);
v_val_2166_ = lean_ctor_get(v___x_2142_, 0);
lean_inc(v_val_2166_);
lean_dec_ref_known(v___x_2142_, 1);
v___y_2119_ = v_directions_2114_;
v___y_2120_ = v_val_2166_;
goto v___jp_2118_;
}
else
{
lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2163_; 
lean_inc_ref(v_buckets_2127_);
lean_inc(v_size_2126_);
v_isSharedCheck_2163_ = !lean_is_exclusive(v_directions_2114_);
if (v_isSharedCheck_2163_ == 0)
{
lean_object* v_unused_2164_; lean_object* v_unused_2165_; 
v_unused_2164_ = lean_ctor_get(v_directions_2114_, 1);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_directions_2114_, 0);
lean_dec(v_unused_2165_);
v___x_2144_ = v_directions_2114_;
v_isShared_2145_ = v_isSharedCheck_2163_;
goto v_resetjp_2143_;
}
else
{
lean_dec(v_directions_2114_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2163_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2146_; lean_object* v_size_x27_2147_; lean_object* v___x_2148_; lean_object* v_buckets_x27_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v___x_2146_ = lean_unsigned_to_nat(1u);
v_size_x27_2147_ = lean_nat_add(v_size_2126_, v___x_2146_);
lean_inc(v_bkt_2141_);
lean_inc(v_size_2126_);
v___x_2148_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2148_, 0, v_lin_2109_);
lean_ctor_set(v___x_2148_, 1, v_size_2126_);
lean_ctor_set(v___x_2148_, 2, v_bkt_2141_);
v_buckets_x27_2149_ = lean_array_uset(v_buckets_2127_, v___x_2140_, v___x_2148_);
v___x_2150_ = lean_unsigned_to_nat(4u);
v___x_2151_ = lean_nat_mul(v_size_x27_2147_, v___x_2150_);
v___x_2152_ = lean_unsigned_to_nat(3u);
v___x_2153_ = lean_nat_div(v___x_2151_, v___x_2152_);
lean_dec(v___x_2151_);
v___x_2154_ = lean_array_get_size(v_buckets_x27_2149_);
v___x_2155_ = lean_nat_dec_le(v___x_2153_, v___x_2154_);
lean_dec(v___x_2153_);
if (v___x_2155_ == 0)
{
lean_object* v_val_2156_; lean_object* v___x_2158_; 
v_val_2156_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_buckets_x27_2149_);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 1, v_val_2156_);
lean_ctor_set(v___x_2144_, 0, v_size_x27_2147_);
v___x_2158_ = v___x_2144_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_size_x27_2147_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_val_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
v___y_2119_ = v___x_2158_;
v___y_2120_ = v_size_2126_;
goto v___jp_2118_;
}
}
else
{
lean_object* v___x_2161_; 
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 1, v_buckets_x27_2149_);
lean_ctor_set(v___x_2144_, 0, v_size_x27_2147_);
v___x_2161_ = v___x_2144_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_size_x27_2147_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v_buckets_x27_2149_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
v___y_2119_ = v___x_2161_;
v___y_2120_ = v_size_2126_;
goto v___jp_2118_;
}
}
}
}
v___jp_2118_:
{
lean_object* v___x_2122_; 
if (v_isShared_2117_ == 0)
{
lean_ctor_set(v___x_2116_, 1, v___y_2119_);
v___x_2122_ = v___x_2116_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v_vars_2113_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v___y_2119_);
v___x_2122_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = lean_st_ref_put(v_a_2110_, v___x_2122_);
v___x_2124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2124_, 0, v___y_2120_);
return v___x_2124_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg___boxed(lean_object* v_lin_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_){
_start:
{
lean_object* v_res_2171_; 
v_res_2171_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2168_, v_a_2169_);
lean_dec(v_a_2169_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(lean_object* v_lin_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v___x_2185_; 
v___x_2185_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2172_, v_a_2173_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___boxed(lean_object* v_lin_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_){
_start:
{
lean_object* v_res_2199_; 
v_res_2199_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(v_lin_2186_, v_a_2187_, v_a_2188_, v_a_2189_, v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_, v_a_2197_);
lean_dec(v_a_2197_);
lean_dec_ref(v_a_2196_);
lean_dec(v_a_2195_);
lean_dec_ref(v_a_2194_);
lean_dec(v_a_2193_);
lean_dec_ref(v_a_2192_);
lean_dec(v_a_2191_);
lean_dec_ref(v_a_2190_);
lean_dec(v_a_2189_);
lean_dec(v_a_2188_);
lean_dec(v_a_2187_);
return v_res_2199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(lean_object* v_00_u03b2_2200_, lean_object* v_a_2201_, lean_object* v_x_2202_){
_start:
{
lean_object* v___x_2203_; 
v___x_2203_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2201_, v_x_2202_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___boxed(lean_object* v_00_u03b2_2204_, lean_object* v_a_2205_, lean_object* v_x_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(v_00_u03b2_2204_, v_a_2205_, v_x_2206_);
lean_dec(v_x_2206_);
lean_dec_ref(v_a_2205_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1(lean_object* v_00_u03b2_2208_, lean_object* v_data_2209_){
_start:
{
lean_object* v___x_2210_; 
v___x_2210_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_data_2209_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1(lean_object* v_00_u03b2_2211_, lean_object* v_i_2212_, lean_object* v_source_2213_, lean_object* v_target_2214_){
_start:
{
lean_object* v___x_2215_; 
v___x_2215_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v_i_2212_, v_source_2213_, v_target_2214_);
return v___x_2215_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2216_, lean_object* v_x_2217_, lean_object* v_x_2218_){
_start:
{
lean_object* v___x_2219_; 
v___x_2219_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_x_2217_, v_x_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(lean_object* v_k_2220_, lean_object* v_t_2221_){
_start:
{
if (!lean_is_scalar(v_t_2221_))
{
lean_object* v_k_2222_; lean_object* v_l_2223_; lean_object* v_r_2224_; uint8_t v___x_2225_; 
v_k_2222_ = lean_ctor_get(v_t_2221_, 1);
v_l_2223_ = lean_ctor_get(v_t_2221_, 3);
v_r_2224_ = lean_ctor_get(v_t_2221_, 4);
v___x_2225_ = lean_nat_dec_lt(v_k_2220_, v_k_2222_);
if (v___x_2225_ == 0)
{
uint8_t v___x_2226_; 
v___x_2226_ = lean_nat_dec_eq(v_k_2220_, v_k_2222_);
if (v___x_2226_ == 0)
{
v_t_2221_ = v_r_2224_;
goto _start;
}
else
{
return v___x_2226_;
}
}
else
{
v_t_2221_ = v_l_2223_;
goto _start;
}
}
else
{
uint8_t v___x_2229_; 
v___x_2229_ = 0;
return v___x_2229_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg___boxed(lean_object* v_k_2230_, lean_object* v_t_2231_){
_start:
{
uint8_t v_res_2232_; lean_object* v_r_2233_; 
v_res_2232_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2230_, v_t_2231_);
lean_dec(v_t_2231_);
lean_dec(v_k_2230_);
v_r_2233_ = lean_box(v_res_2232_);
return v_r_2233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(lean_object* v_e_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_){
_start:
{
lean_object* v_e_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v_t_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; uint8_t v___x_2483_; 
v___x_2483_ = l_Lean_Expr_hasExprMVar(v_e_2259_);
if (v___x_2483_ == 0)
{
lean_inc_ref(v_e_2259_);
v_t_2300_ = v_e_2259_;
v___y_2301_ = v___y_2260_;
v___y_2302_ = v___y_2261_;
v___y_2303_ = v___y_2262_;
v___y_2304_ = v___y_2263_;
v___y_2305_ = v___y_2264_;
v___y_2306_ = v___y_2265_;
v___y_2307_ = v___y_2266_;
v___y_2308_ = v___y_2267_;
v___y_2309_ = v___y_2268_;
v___y_2310_ = v___y_2269_;
v___y_2311_ = v___y_2270_;
goto v___jp_2299_;
}
else
{
lean_object* v___x_2484_; 
lean_inc_ref(v_e_2259_);
v___x_2484_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2259_, v___y_2268_);
if (lean_ptr_tag(v___x_2484_) == 0)
{
lean_object* v_a_2485_; 
v_a_2485_ = lean_ctor_get(v___x_2484_, 0);
lean_inc(v_a_2485_);
lean_dec_ref_known(v___x_2484_, 1);
v_t_2300_ = v_a_2485_;
v___y_2301_ = v___y_2260_;
v___y_2302_ = v___y_2261_;
v___y_2303_ = v___y_2262_;
v___y_2304_ = v___y_2263_;
v___y_2305_ = v___y_2264_;
v___y_2306_ = v___y_2265_;
v___y_2307_ = v___y_2266_;
v___y_2308_ = v___y_2267_;
v___y_2309_ = v___y_2268_;
v___y_2310_ = v___y_2269_;
v___y_2311_ = v___y_2270_;
goto v___jp_2299_;
}
else
{
lean_object* v_a_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2493_; 
lean_dec_ref(v_e_2259_);
v_a_2486_ = lean_ctor_get(v___x_2484_, 0);
v_isSharedCheck_2493_ = !lean_is_exclusive(v___x_2484_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2488_ = v___x_2484_;
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_a_2486_);
lean_dec(v___x_2484_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2493_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v___x_2491_; 
if (v_isShared_2489_ == 0)
{
v___x_2491_ = v___x_2488_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2492_, 0, v_a_2486_);
v___x_2491_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
return v___x_2491_;
}
}
}
}
v___jp_2272_:
{
lean_object* v___x_2281_; 
v___x_2281_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_);
if (lean_ptr_tag(v___x_2281_) == 0)
{
lean_object* v_a_2282_; lean_object* v___x_2284_; uint8_t v_isShared_2285_; uint8_t v_isSharedCheck_2290_; 
v_a_2282_ = lean_ctor_get(v___x_2281_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2281_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2284_ = v___x_2281_;
v_isShared_2285_ = v_isSharedCheck_2290_;
goto v_resetjp_2283_;
}
else
{
lean_inc(v_a_2282_);
lean_dec(v___x_2281_);
v___x_2284_ = lean_box(0);
v_isShared_2285_ = v_isSharedCheck_2290_;
goto v_resetjp_2283_;
}
v_resetjp_2283_:
{
lean_object* v___x_2286_; lean_object* v___x_2288_; 
v___x_2286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2286_, 0, v_a_2282_);
if (v_isShared_2285_ == 0)
{
lean_ctor_set(v___x_2284_, 0, v___x_2286_);
v___x_2288_ = v___x_2284_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2286_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
return v___x_2288_;
}
}
}
else
{
lean_object* v_a_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2298_; 
v_a_2291_ = lean_ctor_get(v___x_2281_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v___x_2281_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2293_ = v___x_2281_;
v_isShared_2294_ = v_isSharedCheck_2298_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_a_2291_);
lean_dec(v___x_2281_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2298_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2296_; 
if (v_isShared_2294_ == 0)
{
v___x_2296_ = v___x_2293_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_a_2291_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
}
v___jp_2299_:
{
lean_object* v___x_2312_; uint8_t v___x_2313_; 
v___x_2312_ = l_Lean_Expr_cleanupAnnotations(v_t_2300_);
lean_dec_ref(v_t_2300_);
v___x_2313_ = l_Lean_Expr_isApp(v___x_2312_);
if (v___x_2313_ == 0)
{
lean_dec_ref(v___x_2312_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2314_; uint8_t v___x_2315_; 
v___x_2314_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2312_);
v___x_2315_ = l_Lean_Expr_isApp(v___x_2314_);
if (v___x_2315_ == 0)
{
lean_dec_ref(v___x_2314_);
lean_dec_ref(v___x_2312_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2316_; uint8_t v___x_2317_; 
v___x_2316_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2314_);
v___x_2317_ = l_Lean_Expr_isApp(v___x_2316_);
if (v___x_2317_ == 0)
{
lean_dec_ref(v___x_2316_);
lean_dec_ref(v___x_2314_);
lean_dec_ref(v___x_2312_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v_arg_2318_; lean_object* v_arg_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; uint8_t v___x_2322_; 
v_arg_2318_ = lean_ctor_get(v___x_2312_, 1);
lean_inc_ref(v_arg_2318_);
lean_dec_ref(v___x_2312_);
v_arg_2319_ = lean_ctor_get(v___x_2314_, 1);
lean_inc_ref(v_arg_2319_);
lean_dec_ref(v___x_2314_);
v___x_2320_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2316_);
v___x_2321_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2));
v___x_2322_ = l_Lean_Expr_isConstOf(v___x_2320_, v___x_2321_);
if (v___x_2322_ == 0)
{
lean_object* v___x_2323_; uint8_t v___x_2324_; 
v___x_2323_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5));
v___x_2324_ = l_Lean_Expr_isConstOf(v___x_2320_, v___x_2323_);
if (v___x_2324_ == 0)
{
uint8_t v___x_2325_; 
v___x_2325_ = l_Lean_Expr_isApp(v___x_2320_);
if (v___x_2325_ == 0)
{
lean_dec_ref(v___x_2320_);
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v___x_2316_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2326_; uint8_t v___x_2327_; 
v___x_2326_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2320_);
lean_dec_ref(v___x_2320_);
v___x_2327_ = l_Lean_Expr_isApp(v___x_2326_);
if (v___x_2327_ == 0)
{
lean_dec_ref(v___x_2326_);
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v___x_2316_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2328_; uint8_t v___x_2329_; 
v___x_2328_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2326_);
lean_dec_ref(v___x_2326_);
v___x_2329_ = l_Lean_Expr_isApp(v___x_2328_);
if (v___x_2329_ == 0)
{
lean_dec_ref(v___x_2328_);
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v___x_2316_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v_arg_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; 
v_arg_2330_ = lean_ctor_get(v___x_2316_, 1);
lean_inc_ref(v_arg_2330_);
lean_dec_ref(v___x_2316_);
v___x_2331_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2328_);
lean_dec_ref(v___x_2328_);
v___x_2332_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8));
v___x_2333_ = l_Lean_Expr_isConstOf(v___x_2331_, v___x_2332_);
if (v___x_2333_ == 0)
{
lean_object* v___x_2334_; uint8_t v___x_2335_; 
v___x_2334_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11));
v___x_2335_ = l_Lean_Expr_isConstOf(v___x_2331_, v___x_2334_);
if (v___x_2335_ == 0)
{
lean_object* v___x_2336_; uint8_t v___x_2337_; 
v___x_2336_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14));
v___x_2337_ = l_Lean_Expr_isConstOf(v___x_2331_, v___x_2336_);
lean_dec_ref(v___x_2331_);
if (v___x_2337_ == 0)
{
lean_dec_ref(v_arg_2330_);
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_2330_, v___y_2309_);
if (lean_ptr_tag(v___x_2338_) == 0)
{
lean_object* v_a_2339_; uint8_t v___x_2340_; 
v_a_2339_ = lean_ctor_get(v___x_2338_, 0);
lean_inc(v_a_2339_);
lean_dec_ref_known(v___x_2338_, 1);
v___x_2340_ = lean_unbox(v_a_2339_);
lean_dec(v_a_2339_);
if (v___x_2340_ == 0)
{
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2341_; 
lean_dec_ref(v_e_2259_);
v___x_2341_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2319_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2341_) == 0)
{
lean_object* v_a_2342_; lean_object* v___x_2343_; 
v_a_2342_ = lean_ctor_get(v___x_2341_, 0);
lean_inc(v_a_2342_);
lean_dec_ref_known(v___x_2341_, 1);
v___x_2343_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2343_) == 0)
{
lean_object* v_a_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2352_; 
v_a_2344_ = lean_ctor_get(v___x_2343_, 0);
v_isSharedCheck_2352_ = !lean_is_exclusive(v___x_2343_);
if (v_isSharedCheck_2352_ == 0)
{
v___x_2346_ = v___x_2343_;
v_isShared_2347_ = v_isSharedCheck_2352_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_a_2344_);
lean_dec(v___x_2343_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2352_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2348_; lean_object* v___x_2350_; 
v___x_2348_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2348_, 0, v_a_2342_);
lean_ctor_set(v___x_2348_, 1, v_a_2344_);
if (v_isShared_2347_ == 0)
{
lean_ctor_set(v___x_2346_, 0, v___x_2348_);
v___x_2350_ = v___x_2346_;
goto v_reusejp_2349_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v___x_2348_);
v___x_2350_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2349_;
}
v_reusejp_2349_:
{
return v___x_2350_;
}
}
}
else
{
lean_dec(v_a_2342_);
return v___x_2343_;
}
}
else
{
lean_dec_ref(v_arg_2318_);
return v___x_2341_;
}
}
}
else
{
lean_object* v_a_2353_; lean_object* v___x_2355_; uint8_t v_isShared_2356_; uint8_t v_isSharedCheck_2360_; 
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2259_);
v_a_2353_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2360_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2360_ == 0)
{
v___x_2355_ = v___x_2338_;
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
else
{
lean_inc(v_a_2353_);
lean_dec(v___x_2338_);
v___x_2355_ = lean_box(0);
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
v_resetjp_2354_:
{
lean_object* v___x_2358_; 
if (v_isShared_2356_ == 0)
{
v___x_2358_ = v___x_2355_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_a_2353_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
}
}
else
{
lean_object* v___x_2361_; 
lean_dec_ref(v___x_2331_);
v___x_2361_ = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_arg_2330_, v___y_2309_);
if (lean_ptr_tag(v___x_2361_) == 0)
{
lean_object* v_a_2362_; uint8_t v___x_2363_; 
v_a_2362_ = lean_ctor_get(v___x_2361_, 0);
lean_inc(v_a_2362_);
lean_dec_ref_known(v___x_2361_, 1);
v___x_2363_ = lean_unbox(v_a_2362_);
lean_dec(v_a_2362_);
if (v___x_2363_ == 0)
{
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2364_; 
lean_dec_ref(v_e_2259_);
v___x_2364_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2319_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2364_) == 0)
{
lean_object* v_a_2365_; lean_object* v___x_2366_; 
v_a_2365_ = lean_ctor_get(v___x_2364_, 0);
lean_inc(v_a_2365_);
lean_dec_ref_known(v___x_2364_, 1);
v___x_2366_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2366_) == 0)
{
lean_object* v_a_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2375_; 
v_a_2367_ = lean_ctor_get(v___x_2366_, 0);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___x_2366_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2369_ = v___x_2366_;
v_isShared_2370_ = v_isSharedCheck_2375_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_a_2367_);
lean_dec(v___x_2366_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2375_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; lean_object* v___x_2373_; 
v___x_2371_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2371_, 0, v_a_2365_);
lean_ctor_set(v___x_2371_, 1, v_a_2367_);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 0, v___x_2371_);
v___x_2373_ = v___x_2369_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v___x_2371_);
v___x_2373_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
return v___x_2373_;
}
}
}
else
{
lean_dec(v_a_2365_);
return v___x_2366_;
}
}
else
{
lean_dec_ref(v_arg_2318_);
return v___x_2364_;
}
}
}
else
{
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2383_; 
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2259_);
v_a_2376_ = lean_ctor_get(v___x_2361_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2378_ = v___x_2361_;
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___x_2361_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
if (v_isShared_2379_ == 0)
{
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2376_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
}
}
else
{
lean_object* v___x_2384_; 
lean_dec_ref(v___x_2331_);
v___x_2384_ = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_2330_, v___y_2309_);
if (lean_ptr_tag(v___x_2384_) == 0)
{
lean_object* v_a_2385_; uint8_t v___x_2386_; 
v_a_2385_ = lean_ctor_get(v___x_2384_, 0);
lean_inc(v_a_2385_);
lean_dec_ref_known(v___x_2384_, 1);
v___x_2386_ = lean_unbox(v_a_2385_);
lean_dec(v_a_2385_);
if (v___x_2386_ == 0)
{
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2387_; 
lean_inc_ref(v_arg_2319_);
v___x_2387_ = l_Lean_Meta_getIntValue_x3f(v_arg_2319_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2387_) == 0)
{
lean_object* v_a_2388_; 
v_a_2388_ = lean_ctor_get(v___x_2387_, 0);
lean_inc(v_a_2388_);
lean_dec_ref_known(v___x_2387_, 1);
if (!lean_is_scalar(v_a_2388_))
{
lean_object* v_val_2410_; lean_object* v___x_2411_; 
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_e_2259_);
v_val_2410_ = lean_ctor_get(v_a_2388_, 0);
lean_inc(v_val_2410_);
lean_dec_ref_known(v_a_2388_, 1);
v___x_2411_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2411_) == 0)
{
lean_object* v_a_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2420_; 
v_a_2412_ = lean_ctor_get(v___x_2411_, 0);
v_isSharedCheck_2420_ = !lean_is_exclusive(v___x_2411_);
if (v_isSharedCheck_2420_ == 0)
{
v___x_2414_ = v___x_2411_;
v_isShared_2415_ = v_isSharedCheck_2420_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_a_2412_);
lean_dec(v___x_2411_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2420_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v___x_2416_; lean_object* v___x_2418_; 
v___x_2416_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2416_, 0, v_val_2410_);
lean_ctor_set(v___x_2416_, 1, v_a_2412_);
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 0, v___x_2416_);
v___x_2418_ = v___x_2414_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v___x_2416_);
v___x_2418_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
return v___x_2418_;
}
}
}
else
{
lean_dec(v_val_2410_);
return v___x_2411_;
}
}
else
{
lean_object* v___x_2389_; 
v___x_2389_ = l_Lean_Meta_getIntValue_x3f(v_arg_2318_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2389_) == 0)
{
lean_object* v_a_2390_; 
v_a_2390_ = lean_ctor_get(v___x_2389_, 0);
lean_inc(v_a_2390_);
lean_dec_ref_known(v___x_2389_, 1);
if (!lean_is_scalar(v_a_2390_))
{
lean_object* v_val_2391_; lean_object* v___x_2392_; 
lean_dec_ref(v_e_2259_);
v_val_2391_ = lean_ctor_get(v_a_2390_, 0);
lean_inc(v_val_2391_);
lean_dec_ref_known(v_a_2390_, 1);
v___x_2392_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2319_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2392_) == 0)
{
lean_object* v_a_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2401_; 
v_a_2393_ = lean_ctor_get(v___x_2392_, 0);
v_isSharedCheck_2401_ = !lean_is_exclusive(v___x_2392_);
if (v_isSharedCheck_2401_ == 0)
{
v___x_2395_ = v___x_2392_;
v_isShared_2396_ = v_isSharedCheck_2401_;
goto v_resetjp_2394_;
}
else
{
lean_inc(v_a_2393_);
lean_dec(v___x_2392_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2401_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v___x_2397_; lean_object* v___x_2399_; 
v___x_2397_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2397_, 0, v_a_2393_);
lean_ctor_set(v___x_2397_, 1, v_val_2391_);
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 0, v___x_2397_);
v___x_2399_ = v___x_2395_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2397_);
v___x_2399_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
return v___x_2399_;
}
}
}
else
{
lean_dec(v_val_2391_);
return v___x_2392_;
}
}
else
{
lean_dec_ref(v_arg_2319_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
}
else
{
lean_object* v_a_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2409_; 
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_e_2259_);
v_a_2402_ = lean_ctor_get(v___x_2389_, 0);
v_isSharedCheck_2409_ = !lean_is_exclusive(v___x_2389_);
if (v_isSharedCheck_2409_ == 0)
{
v___x_2404_ = v___x_2389_;
v_isShared_2405_ = v_isSharedCheck_2409_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_a_2402_);
lean_dec(v___x_2389_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2409_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v___x_2407_; 
if (v_isShared_2405_ == 0)
{
v___x_2407_ = v___x_2404_;
goto v_reusejp_2406_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v_a_2402_);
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
lean_object* v_a_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2428_; 
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2259_);
v_a_2421_ = lean_ctor_get(v___x_2387_, 0);
v_isSharedCheck_2428_ = !lean_is_exclusive(v___x_2387_);
if (v_isSharedCheck_2428_ == 0)
{
v___x_2423_ = v___x_2387_;
v_isShared_2424_ = v_isSharedCheck_2428_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_a_2421_);
lean_dec(v___x_2387_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2428_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v___x_2426_; 
if (v_isShared_2424_ == 0)
{
v___x_2426_ = v___x_2423_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v_a_2421_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
}
}
}
else
{
lean_object* v_a_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2436_; 
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2259_);
v_a_2429_ = lean_ctor_get(v___x_2384_, 0);
v_isSharedCheck_2436_ = !lean_is_exclusive(v___x_2384_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2431_ = v___x_2384_;
v_isShared_2432_ = v_isSharedCheck_2436_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_a_2429_);
lean_dec(v___x_2384_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2436_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2434_; 
if (v_isShared_2432_ == 0)
{
v___x_2434_ = v___x_2431_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v_a_2429_);
v___x_2434_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
return v___x_2434_;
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
lean_object* v___x_2437_; 
lean_dec_ref(v___x_2320_);
lean_dec_ref(v_arg_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v___x_2316_);
lean_inc_ref(v_e_2259_);
v___x_2437_ = l_Lean_Meta_getIntValue_x3f(v_e_2259_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2437_) == 0)
{
lean_object* v_a_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2453_; 
v_a_2438_ = lean_ctor_get(v___x_2437_, 0);
v_isSharedCheck_2453_ = !lean_is_exclusive(v___x_2437_);
if (v_isSharedCheck_2453_ == 0)
{
v___x_2440_ = v___x_2437_;
v_isShared_2441_ = v_isSharedCheck_2453_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_a_2438_);
lean_dec(v___x_2437_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2453_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
if (lean_obj_tag(v_a_2438_) == 1)
{
lean_object* v_val_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2452_; 
lean_dec_ref(v_e_2259_);
v_val_2442_ = lean_ctor_get(v_a_2438_, 0);
v_isSharedCheck_2452_ = !lean_is_exclusive(v_a_2438_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2444_ = v_a_2438_;
v_isShared_2445_ = v_isSharedCheck_2452_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_val_2442_);
lean_dec(v_a_2438_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2452_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
lean_object* v___x_2447_; 
if (v_isShared_2445_ == 0)
{
lean_ctor_set_tag(v___x_2444_, 0);
v___x_2447_ = v___x_2444_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v_val_2442_);
v___x_2447_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
lean_object* v___x_2449_; 
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 0, v___x_2447_);
v___x_2449_ = v___x_2440_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2447_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
else
{
lean_del_object(v___x_2440_);
lean_dec(v_a_2438_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
}
}
else
{
lean_object* v_a_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2461_; 
lean_dec_ref(v_e_2259_);
v_a_2454_ = lean_ctor_get(v___x_2437_, 0);
v_isSharedCheck_2461_ = !lean_is_exclusive(v___x_2437_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2456_ = v___x_2437_;
v_isShared_2457_ = v_isSharedCheck_2461_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_a_2454_);
lean_dec(v___x_2437_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2461_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
lean_object* v___x_2459_; 
if (v_isShared_2457_ == 0)
{
v___x_2459_ = v___x_2456_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v_a_2454_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
}
else
{
lean_object* v___x_2462_; 
lean_dec_ref(v___x_2320_);
lean_dec_ref(v___x_2316_);
v___x_2462_ = l_Lean_Meta_Structural_isInstNegInt___redArg(v_arg_2319_, v___y_2309_);
if (lean_ptr_tag(v___x_2462_) == 0)
{
lean_object* v_a_2463_; uint8_t v___x_2464_; 
v_a_2463_ = lean_ctor_get(v___x_2462_, 0);
lean_inc(v_a_2463_);
lean_dec_ref_known(v___x_2462_, 1);
v___x_2464_ = lean_unbox(v_a_2463_);
lean_dec(v_a_2463_);
if (v___x_2464_ == 0)
{
lean_dec_ref(v_arg_2318_);
v_e_2273_ = v_e_2259_;
v___y_2274_ = v___y_2301_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
v___y_2280_ = v___y_2311_;
goto v___jp_2272_;
}
else
{
lean_object* v___x_2465_; 
lean_dec_ref(v_e_2259_);
v___x_2465_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
if (lean_ptr_tag(v___x_2465_) == 0)
{
lean_object* v_a_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2474_; 
v_a_2466_ = lean_ctor_get(v___x_2465_, 0);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2465_);
if (v_isSharedCheck_2474_ == 0)
{
v___x_2468_ = v___x_2465_;
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_a_2466_);
lean_dec(v___x_2465_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2470_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2470_, 0, v_a_2466_);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 0, v___x_2470_);
v___x_2472_ = v___x_2468_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v___x_2470_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
}
else
{
return v___x_2465_;
}
}
}
else
{
lean_object* v_a_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2482_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2259_);
v_a_2475_ = lean_ctor_get(v___x_2462_, 0);
v_isSharedCheck_2482_ = !lean_is_exclusive(v___x_2462_);
if (v_isSharedCheck_2482_ == 0)
{
v___x_2477_ = v___x_2462_;
v_isShared_2478_ = v_isSharedCheck_2482_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_a_2475_);
lean_dec(v___x_2462_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2482_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v___x_2480_; 
if (v_isShared_2478_ == 0)
{
v___x_2480_ = v___x_2477_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v_a_2475_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
return v___x_2480_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___boxed(lean_object* v_e_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_){
_start:
{
lean_object* v_res_2507_; 
v_res_2507_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_);
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2499_);
lean_dec_ref(v___y_2498_);
lean_dec(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec(v___y_2495_);
return v_res_2507_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(lean_object* v_k_2508_, lean_object* v_v_2509_, lean_object* v_t_2510_){
_start:
{
if (!lean_is_scalar(v_t_2510_))
{
lean_object* v_size_2511_; lean_object* v_k_2512_; lean_object* v_v_2513_; lean_object* v_l_2514_; lean_object* v_r_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2796_; 
v_size_2511_ = lean_ctor_get(v_t_2510_, 0);
v_k_2512_ = lean_ctor_get(v_t_2510_, 1);
v_v_2513_ = lean_ctor_get(v_t_2510_, 2);
v_l_2514_ = lean_ctor_get(v_t_2510_, 3);
v_r_2515_ = lean_ctor_get(v_t_2510_, 4);
v_isSharedCheck_2796_ = !lean_is_exclusive(v_t_2510_);
if (v_isSharedCheck_2796_ == 0)
{
v___x_2517_ = v_t_2510_;
v_isShared_2518_ = v_isSharedCheck_2796_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_r_2515_);
lean_inc(v_l_2514_);
lean_inc(v_v_2513_);
lean_inc(v_k_2512_);
lean_inc(v_size_2511_);
lean_dec(v_t_2510_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2796_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
uint8_t v___x_2519_; 
v___x_2519_ = lean_nat_dec_lt(v_k_2508_, v_k_2512_);
if (v___x_2519_ == 0)
{
uint8_t v___x_2520_; 
v___x_2520_ = lean_nat_dec_eq(v_k_2508_, v_k_2512_);
if (v___x_2520_ == 0)
{
lean_object* v_impl_2521_; lean_object* v___x_2522_; 
lean_dec(v_size_2511_);
v_impl_2521_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2508_, v_v_2509_, v_r_2515_);
v___x_2522_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2514_))
{
lean_object* v_size_2523_; lean_object* v_size_2524_; lean_object* v_k_2525_; lean_object* v_v_2526_; lean_object* v_l_2527_; lean_object* v_r_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; uint8_t v___x_2531_; 
v_size_2523_ = lean_ctor_get(v_l_2514_, 0);
v_size_2524_ = lean_ctor_get(v_impl_2521_, 0);
v_k_2525_ = lean_ctor_get(v_impl_2521_, 1);
v_v_2526_ = lean_ctor_get(v_impl_2521_, 2);
v_l_2527_ = lean_ctor_get(v_impl_2521_, 3);
lean_inc(v_l_2527_);
v_r_2528_ = lean_ctor_get(v_impl_2521_, 4);
v___x_2529_ = lean_unsigned_to_nat(3u);
v___x_2530_ = lean_nat_mul(v___x_2529_, v_size_2523_);
v___x_2531_ = lean_nat_dec_lt(v___x_2530_, v_size_2524_);
lean_dec(v___x_2530_);
if (v___x_2531_ == 0)
{
lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2535_; 
lean_dec(v_l_2527_);
v___x_2532_ = lean_nat_add(v___x_2522_, v_size_2523_);
v___x_2533_ = lean_nat_add(v___x_2532_, v_size_2524_);
lean_dec(v___x_2532_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v_impl_2521_);
lean_ctor_set(v___x_2517_, 0, v___x_2533_);
v___x_2535_ = v___x_2517_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v___x_2533_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2536_, 3, v_l_2514_);
lean_ctor_set(v_reuseFailAlloc_2536_, 4, v_impl_2521_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
return v___x_2535_;
}
}
else
{
lean_object* v___x_2538_; uint8_t v_isShared_2539_; uint8_t v_isSharedCheck_2600_; 
lean_inc(v_r_2528_);
lean_inc(v_v_2526_);
lean_inc(v_k_2525_);
lean_inc(v_size_2524_);
v_isSharedCheck_2600_ = !lean_is_exclusive(v_impl_2521_);
if (v_isSharedCheck_2600_ == 0)
{
lean_object* v_unused_2601_; lean_object* v_unused_2602_; lean_object* v_unused_2603_; lean_object* v_unused_2604_; lean_object* v_unused_2605_; 
v_unused_2601_ = lean_ctor_get(v_impl_2521_, 4);
lean_dec(v_unused_2601_);
v_unused_2602_ = lean_ctor_get(v_impl_2521_, 3);
lean_dec(v_unused_2602_);
v_unused_2603_ = lean_ctor_get(v_impl_2521_, 2);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_impl_2521_, 1);
lean_dec(v_unused_2604_);
v_unused_2605_ = lean_ctor_get(v_impl_2521_, 0);
lean_dec(v_unused_2605_);
v___x_2538_ = v_impl_2521_;
v_isShared_2539_ = v_isSharedCheck_2600_;
goto v_resetjp_2537_;
}
else
{
lean_dec(v_impl_2521_);
v___x_2538_ = lean_box(0);
v_isShared_2539_ = v_isSharedCheck_2600_;
goto v_resetjp_2537_;
}
v_resetjp_2537_:
{
lean_object* v_size_2540_; lean_object* v_k_2541_; lean_object* v_v_2542_; lean_object* v_l_2543_; lean_object* v_r_2544_; lean_object* v_size_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; 
v_size_2540_ = lean_ctor_get(v_l_2527_, 0);
v_k_2541_ = lean_ctor_get(v_l_2527_, 1);
v_v_2542_ = lean_ctor_get(v_l_2527_, 2);
v_l_2543_ = lean_ctor_get(v_l_2527_, 3);
v_r_2544_ = lean_ctor_get(v_l_2527_, 4);
v_size_2545_ = lean_ctor_get(v_r_2528_, 0);
v___x_2546_ = lean_unsigned_to_nat(2u);
v___x_2547_ = lean_nat_mul(v___x_2546_, v_size_2545_);
v___x_2548_ = lean_nat_dec_lt(v_size_2540_, v___x_2547_);
lean_dec(v___x_2547_);
if (v___x_2548_ == 0)
{
lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2576_; 
lean_inc(v_r_2544_);
lean_inc(v_l_2543_);
lean_inc(v_v_2542_);
lean_inc(v_k_2541_);
v_isSharedCheck_2576_ = !lean_is_exclusive(v_l_2527_);
if (v_isSharedCheck_2576_ == 0)
{
lean_object* v_unused_2577_; lean_object* v_unused_2578_; lean_object* v_unused_2579_; lean_object* v_unused_2580_; lean_object* v_unused_2581_; 
v_unused_2577_ = lean_ctor_get(v_l_2527_, 4);
lean_dec(v_unused_2577_);
v_unused_2578_ = lean_ctor_get(v_l_2527_, 3);
lean_dec(v_unused_2578_);
v_unused_2579_ = lean_ctor_get(v_l_2527_, 2);
lean_dec(v_unused_2579_);
v_unused_2580_ = lean_ctor_get(v_l_2527_, 1);
lean_dec(v_unused_2580_);
v_unused_2581_ = lean_ctor_get(v_l_2527_, 0);
lean_dec(v_unused_2581_);
v___x_2550_ = v_l_2527_;
v_isShared_2551_ = v_isSharedCheck_2576_;
goto v_resetjp_2549_;
}
else
{
lean_dec(v_l_2527_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2576_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2566_; 
v___x_2552_ = lean_nat_add(v___x_2522_, v_size_2523_);
v___x_2553_ = lean_nat_add(v___x_2552_, v_size_2524_);
lean_dec(v_size_2524_);
if (!lean_is_scalar(v_l_2543_))
{
lean_object* v_size_2574_; 
v_size_2574_ = lean_ctor_get(v_l_2543_, 0);
lean_inc(v_size_2574_);
v___y_2566_ = v_size_2574_;
goto v___jp_2565_;
}
else
{
lean_object* v___x_2575_; 
v___x_2575_ = lean_unsigned_to_nat(0u);
v___y_2566_ = v___x_2575_;
goto v___jp_2565_;
}
v___jp_2554_:
{
lean_object* v___x_2558_; lean_object* v___x_2560_; 
v___x_2558_ = lean_nat_add(v___y_2556_, v___y_2557_);
lean_dec(v___y_2557_);
lean_dec(v___y_2556_);
if (v_isShared_2551_ == 0)
{
lean_ctor_set(v___x_2550_, 4, v_r_2528_);
lean_ctor_set(v___x_2550_, 3, v_r_2544_);
lean_ctor_set(v___x_2550_, 2, v_v_2526_);
lean_ctor_set(v___x_2550_, 1, v_k_2525_);
lean_ctor_set(v___x_2550_, 0, v___x_2558_);
v___x_2560_ = v___x_2550_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2564_; 
v_reuseFailAlloc_2564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2564_, 0, v___x_2558_);
lean_ctor_set(v_reuseFailAlloc_2564_, 1, v_k_2525_);
lean_ctor_set(v_reuseFailAlloc_2564_, 2, v_v_2526_);
lean_ctor_set(v_reuseFailAlloc_2564_, 3, v_r_2544_);
lean_ctor_set(v_reuseFailAlloc_2564_, 4, v_r_2528_);
v___x_2560_ = v_reuseFailAlloc_2564_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
lean_object* v___x_2562_; 
if (v_isShared_2539_ == 0)
{
lean_ctor_set(v___x_2538_, 4, v___x_2560_);
lean_ctor_set(v___x_2538_, 3, v___y_2555_);
lean_ctor_set(v___x_2538_, 2, v_v_2542_);
lean_ctor_set(v___x_2538_, 1, v_k_2541_);
lean_ctor_set(v___x_2538_, 0, v___x_2553_);
v___x_2562_ = v___x_2538_;
goto v_reusejp_2561_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v___x_2553_);
lean_ctor_set(v_reuseFailAlloc_2563_, 1, v_k_2541_);
lean_ctor_set(v_reuseFailAlloc_2563_, 2, v_v_2542_);
lean_ctor_set(v_reuseFailAlloc_2563_, 3, v___y_2555_);
lean_ctor_set(v_reuseFailAlloc_2563_, 4, v___x_2560_);
v___x_2562_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2561_;
}
v_reusejp_2561_:
{
return v___x_2562_;
}
}
}
v___jp_2565_:
{
lean_object* v___x_2567_; lean_object* v___x_2569_; 
v___x_2567_ = lean_nat_add(v___x_2552_, v___y_2566_);
lean_dec(v___y_2566_);
lean_dec(v___x_2552_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v_l_2543_);
lean_ctor_set(v___x_2517_, 0, v___x_2567_);
v___x_2569_ = v___x_2517_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2573_; 
v_reuseFailAlloc_2573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2573_, 0, v___x_2567_);
lean_ctor_set(v_reuseFailAlloc_2573_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2573_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2573_, 3, v_l_2514_);
lean_ctor_set(v_reuseFailAlloc_2573_, 4, v_l_2543_);
v___x_2569_ = v_reuseFailAlloc_2573_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
lean_object* v___x_2570_; 
v___x_2570_ = lean_nat_add(v___x_2522_, v_size_2545_);
if (!lean_is_scalar(v_r_2544_))
{
lean_object* v_size_2571_; 
v_size_2571_ = lean_ctor_get(v_r_2544_, 0);
lean_inc(v_size_2571_);
v___y_2555_ = v___x_2569_;
v___y_2556_ = v___x_2570_;
v___y_2557_ = v_size_2571_;
goto v___jp_2554_;
}
else
{
lean_object* v___x_2572_; 
v___x_2572_ = lean_unsigned_to_nat(0u);
v___y_2555_ = v___x_2569_;
v___y_2556_ = v___x_2570_;
v___y_2557_ = v___x_2572_;
goto v___jp_2554_;
}
}
}
}
}
else
{
lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2586_; 
lean_del_object(v___x_2517_);
v___x_2582_ = lean_nat_add(v___x_2522_, v_size_2523_);
v___x_2583_ = lean_nat_add(v___x_2582_, v_size_2524_);
lean_dec(v_size_2524_);
v___x_2584_ = lean_nat_add(v___x_2582_, v_size_2540_);
lean_dec(v___x_2582_);
lean_inc_ref(v_l_2514_);
if (v_isShared_2539_ == 0)
{
lean_ctor_set(v___x_2538_, 4, v_l_2527_);
lean_ctor_set(v___x_2538_, 3, v_l_2514_);
lean_ctor_set(v___x_2538_, 2, v_v_2513_);
lean_ctor_set(v___x_2538_, 1, v_k_2512_);
lean_ctor_set(v___x_2538_, 0, v___x_2584_);
v___x_2586_ = v___x_2538_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2599_; 
v_reuseFailAlloc_2599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2599_, 0, v___x_2584_);
lean_ctor_set(v_reuseFailAlloc_2599_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2599_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2599_, 3, v_l_2514_);
lean_ctor_set(v_reuseFailAlloc_2599_, 4, v_l_2527_);
v___x_2586_ = v_reuseFailAlloc_2599_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2593_; 
v_isSharedCheck_2593_ = !lean_is_exclusive(v_l_2514_);
if (v_isSharedCheck_2593_ == 0)
{
lean_object* v_unused_2594_; lean_object* v_unused_2595_; lean_object* v_unused_2596_; lean_object* v_unused_2597_; lean_object* v_unused_2598_; 
v_unused_2594_ = lean_ctor_get(v_l_2514_, 4);
lean_dec(v_unused_2594_);
v_unused_2595_ = lean_ctor_get(v_l_2514_, 3);
lean_dec(v_unused_2595_);
v_unused_2596_ = lean_ctor_get(v_l_2514_, 2);
lean_dec(v_unused_2596_);
v_unused_2597_ = lean_ctor_get(v_l_2514_, 1);
lean_dec(v_unused_2597_);
v_unused_2598_ = lean_ctor_get(v_l_2514_, 0);
lean_dec(v_unused_2598_);
v___x_2588_ = v_l_2514_;
v_isShared_2589_ = v_isSharedCheck_2593_;
goto v_resetjp_2587_;
}
else
{
lean_dec(v_l_2514_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2593_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v___x_2591_; 
if (v_isShared_2589_ == 0)
{
lean_ctor_set(v___x_2588_, 4, v_r_2528_);
lean_ctor_set(v___x_2588_, 3, v___x_2586_);
lean_ctor_set(v___x_2588_, 2, v_v_2526_);
lean_ctor_set(v___x_2588_, 1, v_k_2525_);
lean_ctor_set(v___x_2588_, 0, v___x_2583_);
v___x_2591_ = v___x_2588_;
goto v_reusejp_2590_;
}
else
{
lean_object* v_reuseFailAlloc_2592_; 
v_reuseFailAlloc_2592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2592_, 0, v___x_2583_);
lean_ctor_set(v_reuseFailAlloc_2592_, 1, v_k_2525_);
lean_ctor_set(v_reuseFailAlloc_2592_, 2, v_v_2526_);
lean_ctor_set(v_reuseFailAlloc_2592_, 3, v___x_2586_);
lean_ctor_set(v_reuseFailAlloc_2592_, 4, v_r_2528_);
v___x_2591_ = v_reuseFailAlloc_2592_;
goto v_reusejp_2590_;
}
v_reusejp_2590_:
{
return v___x_2591_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2606_; 
v_l_2606_ = lean_ctor_get(v_impl_2521_, 3);
lean_inc(v_l_2606_);
if (!lean_is_scalar(v_l_2606_))
{
lean_object* v_r_2607_; lean_object* v_k_2608_; lean_object* v_v_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2632_; 
v_r_2607_ = lean_ctor_get(v_impl_2521_, 4);
v_k_2608_ = lean_ctor_get(v_impl_2521_, 1);
v_v_2609_ = lean_ctor_get(v_impl_2521_, 2);
v_isSharedCheck_2632_ = !lean_is_exclusive(v_impl_2521_);
if (v_isSharedCheck_2632_ == 0)
{
lean_object* v_unused_2633_; lean_object* v_unused_2634_; 
v_unused_2633_ = lean_ctor_get(v_impl_2521_, 3);
lean_dec(v_unused_2633_);
v_unused_2634_ = lean_ctor_get(v_impl_2521_, 0);
lean_dec(v_unused_2634_);
v___x_2611_ = v_impl_2521_;
v_isShared_2612_ = v_isSharedCheck_2632_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_r_2607_);
lean_inc(v_v_2609_);
lean_inc(v_k_2608_);
lean_dec(v_impl_2521_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2632_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v_k_2613_; lean_object* v_v_2614_; lean_object* v___x_2616_; uint8_t v_isShared_2617_; uint8_t v_isSharedCheck_2628_; 
v_k_2613_ = lean_ctor_get(v_l_2606_, 1);
v_v_2614_ = lean_ctor_get(v_l_2606_, 2);
v_isSharedCheck_2628_ = !lean_is_exclusive(v_l_2606_);
if (v_isSharedCheck_2628_ == 0)
{
lean_object* v_unused_2629_; lean_object* v_unused_2630_; lean_object* v_unused_2631_; 
v_unused_2629_ = lean_ctor_get(v_l_2606_, 4);
lean_dec(v_unused_2629_);
v_unused_2630_ = lean_ctor_get(v_l_2606_, 3);
lean_dec(v_unused_2630_);
v_unused_2631_ = lean_ctor_get(v_l_2606_, 0);
lean_dec(v_unused_2631_);
v___x_2616_ = v_l_2606_;
v_isShared_2617_ = v_isSharedCheck_2628_;
goto v_resetjp_2615_;
}
else
{
lean_inc(v_v_2614_);
lean_inc(v_k_2613_);
lean_dec(v_l_2606_);
v___x_2616_ = lean_box(0);
v_isShared_2617_ = v_isSharedCheck_2628_;
goto v_resetjp_2615_;
}
v_resetjp_2615_:
{
lean_object* v___x_2618_; lean_object* v___x_2620_; 
v___x_2618_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2607_, 2);
if (v_isShared_2617_ == 0)
{
lean_ctor_set(v___x_2616_, 4, v_r_2607_);
lean_ctor_set(v___x_2616_, 3, v_r_2607_);
lean_ctor_set(v___x_2616_, 2, v_v_2513_);
lean_ctor_set(v___x_2616_, 1, v_k_2512_);
lean_ctor_set(v___x_2616_, 0, v___x_2522_);
v___x_2620_ = v___x_2616_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2627_; 
v_reuseFailAlloc_2627_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2627_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2627_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2627_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2627_, 3, v_r_2607_);
lean_ctor_set(v_reuseFailAlloc_2627_, 4, v_r_2607_);
v___x_2620_ = v_reuseFailAlloc_2627_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
lean_object* v___x_2622_; 
lean_inc(v_r_2607_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 3, v_r_2607_);
lean_ctor_set(v___x_2611_, 0, v___x_2522_);
v___x_2622_ = v___x_2611_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2626_, 1, v_k_2608_);
lean_ctor_set(v_reuseFailAlloc_2626_, 2, v_v_2609_);
lean_ctor_set(v_reuseFailAlloc_2626_, 3, v_r_2607_);
lean_ctor_set(v_reuseFailAlloc_2626_, 4, v_r_2607_);
v___x_2622_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
lean_object* v___x_2624_; 
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v___x_2622_);
lean_ctor_set(v___x_2517_, 3, v___x_2620_);
lean_ctor_set(v___x_2517_, 2, v_v_2614_);
lean_ctor_set(v___x_2517_, 1, v_k_2613_);
lean_ctor_set(v___x_2517_, 0, v___x_2618_);
v___x_2624_ = v___x_2517_;
goto v_reusejp_2623_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v___x_2618_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_k_2613_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v_v_2614_);
lean_ctor_set(v_reuseFailAlloc_2625_, 3, v___x_2620_);
lean_ctor_set(v_reuseFailAlloc_2625_, 4, v___x_2622_);
v___x_2624_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2623_;
}
v_reusejp_2623_:
{
return v___x_2624_;
}
}
}
}
}
}
else
{
lean_object* v_r_2635_; 
v_r_2635_ = lean_ctor_get(v_impl_2521_, 4);
lean_inc(v_r_2635_);
if (!lean_is_scalar(v_r_2635_))
{
lean_object* v_k_2636_; lean_object* v_v_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2648_; 
v_k_2636_ = lean_ctor_get(v_impl_2521_, 1);
v_v_2637_ = lean_ctor_get(v_impl_2521_, 2);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_impl_2521_);
if (v_isSharedCheck_2648_ == 0)
{
lean_object* v_unused_2649_; lean_object* v_unused_2650_; lean_object* v_unused_2651_; 
v_unused_2649_ = lean_ctor_get(v_impl_2521_, 4);
lean_dec(v_unused_2649_);
v_unused_2650_ = lean_ctor_get(v_impl_2521_, 3);
lean_dec(v_unused_2650_);
v_unused_2651_ = lean_ctor_get(v_impl_2521_, 0);
lean_dec(v_unused_2651_);
v___x_2639_ = v_impl_2521_;
v_isShared_2640_ = v_isSharedCheck_2648_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_v_2637_);
lean_inc(v_k_2636_);
lean_dec(v_impl_2521_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2648_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2641_; lean_object* v___x_2643_; 
v___x_2641_ = lean_unsigned_to_nat(3u);
if (v_isShared_2640_ == 0)
{
lean_ctor_set(v___x_2639_, 4, v_l_2606_);
lean_ctor_set(v___x_2639_, 2, v_v_2513_);
lean_ctor_set(v___x_2639_, 1, v_k_2512_);
lean_ctor_set(v___x_2639_, 0, v___x_2522_);
v___x_2643_ = v___x_2639_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2647_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2647_, 3, v_l_2606_);
lean_ctor_set(v_reuseFailAlloc_2647_, 4, v_l_2606_);
v___x_2643_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
lean_object* v___x_2645_; 
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v_r_2635_);
lean_ctor_set(v___x_2517_, 3, v___x_2643_);
lean_ctor_set(v___x_2517_, 2, v_v_2637_);
lean_ctor_set(v___x_2517_, 1, v_k_2636_);
lean_ctor_set(v___x_2517_, 0, v___x_2641_);
v___x_2645_ = v___x_2517_;
goto v_reusejp_2644_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v___x_2641_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v_k_2636_);
lean_ctor_set(v_reuseFailAlloc_2646_, 2, v_v_2637_);
lean_ctor_set(v_reuseFailAlloc_2646_, 3, v___x_2643_);
lean_ctor_set(v_reuseFailAlloc_2646_, 4, v_r_2635_);
v___x_2645_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2644_;
}
v_reusejp_2644_:
{
return v___x_2645_;
}
}
}
}
else
{
lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2652_ = lean_unsigned_to_nat(2u);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v_impl_2521_);
lean_ctor_set(v___x_2517_, 3, v_r_2635_);
lean_ctor_set(v___x_2517_, 0, v___x_2652_);
v___x_2654_ = v___x_2517_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2655_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2655_, 3, v_r_2635_);
lean_ctor_set(v_reuseFailAlloc_2655_, 4, v_impl_2521_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
}
}
}
else
{
lean_object* v___x_2657_; 
lean_dec(v_v_2513_);
lean_dec(v_k_2512_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 2, v_v_2509_);
lean_ctor_set(v___x_2517_, 1, v_k_2508_);
v___x_2657_ = v___x_2517_;
goto v_reusejp_2656_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_size_2511_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_k_2508_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_v_2509_);
lean_ctor_set(v_reuseFailAlloc_2658_, 3, v_l_2514_);
lean_ctor_set(v_reuseFailAlloc_2658_, 4, v_r_2515_);
v___x_2657_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2656_;
}
v_reusejp_2656_:
{
return v___x_2657_;
}
}
}
else
{
lean_object* v_impl_2659_; lean_object* v___x_2660_; 
lean_dec(v_size_2511_);
v_impl_2659_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2508_, v_v_2509_, v_l_2514_);
v___x_2660_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2515_))
{
lean_object* v_size_2661_; lean_object* v_size_2662_; lean_object* v_k_2663_; lean_object* v_v_2664_; lean_object* v_l_2665_; lean_object* v_r_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; 
v_size_2661_ = lean_ctor_get(v_r_2515_, 0);
v_size_2662_ = lean_ctor_get(v_impl_2659_, 0);
v_k_2663_ = lean_ctor_get(v_impl_2659_, 1);
v_v_2664_ = lean_ctor_get(v_impl_2659_, 2);
v_l_2665_ = lean_ctor_get(v_impl_2659_, 3);
v_r_2666_ = lean_ctor_get(v_impl_2659_, 4);
lean_inc(v_r_2666_);
v___x_2667_ = lean_unsigned_to_nat(3u);
v___x_2668_ = lean_nat_mul(v___x_2667_, v_size_2661_);
v___x_2669_ = lean_nat_dec_lt(v___x_2668_, v_size_2662_);
lean_dec(v___x_2668_);
if (v___x_2669_ == 0)
{
lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2673_; 
lean_dec(v_r_2666_);
v___x_2670_ = lean_nat_add(v___x_2660_, v_size_2662_);
v___x_2671_ = lean_nat_add(v___x_2670_, v_size_2661_);
lean_dec(v___x_2670_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 3, v_impl_2659_);
lean_ctor_set(v___x_2517_, 0, v___x_2671_);
v___x_2673_ = v___x_2517_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v___x_2671_);
lean_ctor_set(v_reuseFailAlloc_2674_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2674_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2674_, 3, v_impl_2659_);
lean_ctor_set(v_reuseFailAlloc_2674_, 4, v_r_2515_);
v___x_2673_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2672_;
}
v_reusejp_2672_:
{
return v___x_2673_;
}
}
else
{
lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2740_; 
lean_inc(v_l_2665_);
lean_inc(v_v_2664_);
lean_inc(v_k_2663_);
lean_inc(v_size_2662_);
v_isSharedCheck_2740_ = !lean_is_exclusive(v_impl_2659_);
if (v_isSharedCheck_2740_ == 0)
{
lean_object* v_unused_2741_; lean_object* v_unused_2742_; lean_object* v_unused_2743_; lean_object* v_unused_2744_; lean_object* v_unused_2745_; 
v_unused_2741_ = lean_ctor_get(v_impl_2659_, 4);
lean_dec(v_unused_2741_);
v_unused_2742_ = lean_ctor_get(v_impl_2659_, 3);
lean_dec(v_unused_2742_);
v_unused_2743_ = lean_ctor_get(v_impl_2659_, 2);
lean_dec(v_unused_2743_);
v_unused_2744_ = lean_ctor_get(v_impl_2659_, 1);
lean_dec(v_unused_2744_);
v_unused_2745_ = lean_ctor_get(v_impl_2659_, 0);
lean_dec(v_unused_2745_);
v___x_2676_ = v_impl_2659_;
v_isShared_2677_ = v_isSharedCheck_2740_;
goto v_resetjp_2675_;
}
else
{
lean_dec(v_impl_2659_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2740_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v_size_2678_; lean_object* v_size_2679_; lean_object* v_k_2680_; lean_object* v_v_2681_; lean_object* v_l_2682_; lean_object* v_r_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; uint8_t v___x_2686_; 
v_size_2678_ = lean_ctor_get(v_l_2665_, 0);
v_size_2679_ = lean_ctor_get(v_r_2666_, 0);
v_k_2680_ = lean_ctor_get(v_r_2666_, 1);
v_v_2681_ = lean_ctor_get(v_r_2666_, 2);
v_l_2682_ = lean_ctor_get(v_r_2666_, 3);
v_r_2683_ = lean_ctor_get(v_r_2666_, 4);
v___x_2684_ = lean_unsigned_to_nat(2u);
v___x_2685_ = lean_nat_mul(v___x_2684_, v_size_2678_);
v___x_2686_ = lean_nat_dec_lt(v_size_2679_, v___x_2685_);
lean_dec(v___x_2685_);
if (v___x_2686_ == 0)
{
lean_object* v___x_2688_; uint8_t v_isShared_2689_; uint8_t v_isSharedCheck_2715_; 
lean_inc(v_r_2683_);
lean_inc(v_l_2682_);
lean_inc(v_v_2681_);
lean_inc(v_k_2680_);
v_isSharedCheck_2715_ = !lean_is_exclusive(v_r_2666_);
if (v_isSharedCheck_2715_ == 0)
{
lean_object* v_unused_2716_; lean_object* v_unused_2717_; lean_object* v_unused_2718_; lean_object* v_unused_2719_; lean_object* v_unused_2720_; 
v_unused_2716_ = lean_ctor_get(v_r_2666_, 4);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_r_2666_, 3);
lean_dec(v_unused_2717_);
v_unused_2718_ = lean_ctor_get(v_r_2666_, 2);
lean_dec(v_unused_2718_);
v_unused_2719_ = lean_ctor_get(v_r_2666_, 1);
lean_dec(v_unused_2719_);
v_unused_2720_ = lean_ctor_get(v_r_2666_, 0);
lean_dec(v_unused_2720_);
v___x_2688_ = v_r_2666_;
v_isShared_2689_ = v_isSharedCheck_2715_;
goto v_resetjp_2687_;
}
else
{
lean_dec(v_r_2666_);
v___x_2688_ = lean_box(0);
v_isShared_2689_ = v_isSharedCheck_2715_;
goto v_resetjp_2687_;
}
v_resetjp_2687_:
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___x_2703_; lean_object* v___y_2705_; 
v___x_2690_ = lean_nat_add(v___x_2660_, v_size_2662_);
lean_dec(v_size_2662_);
v___x_2691_ = lean_nat_add(v___x_2690_, v_size_2661_);
lean_dec(v___x_2690_);
v___x_2703_ = lean_nat_add(v___x_2660_, v_size_2678_);
if (!lean_is_scalar(v_l_2682_))
{
lean_object* v_size_2713_; 
v_size_2713_ = lean_ctor_get(v_l_2682_, 0);
lean_inc(v_size_2713_);
v___y_2705_ = v_size_2713_;
goto v___jp_2704_;
}
else
{
lean_object* v___x_2714_; 
v___x_2714_ = lean_unsigned_to_nat(0u);
v___y_2705_ = v___x_2714_;
goto v___jp_2704_;
}
v___jp_2692_:
{
lean_object* v___x_2696_; lean_object* v___x_2698_; 
v___x_2696_ = lean_nat_add(v___y_2694_, v___y_2695_);
lean_dec(v___y_2695_);
lean_dec(v___y_2694_);
if (v_isShared_2689_ == 0)
{
lean_ctor_set(v___x_2688_, 4, v_r_2515_);
lean_ctor_set(v___x_2688_, 3, v_r_2683_);
lean_ctor_set(v___x_2688_, 2, v_v_2513_);
lean_ctor_set(v___x_2688_, 1, v_k_2512_);
lean_ctor_set(v___x_2688_, 0, v___x_2696_);
v___x_2698_ = v___x_2688_;
goto v_reusejp_2697_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v___x_2696_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2702_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2702_, 3, v_r_2683_);
lean_ctor_set(v_reuseFailAlloc_2702_, 4, v_r_2515_);
v___x_2698_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2697_;
}
v_reusejp_2697_:
{
lean_object* v___x_2700_; 
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 4, v___x_2698_);
lean_ctor_set(v___x_2676_, 3, v___y_2693_);
lean_ctor_set(v___x_2676_, 2, v_v_2681_);
lean_ctor_set(v___x_2676_, 1, v_k_2680_);
lean_ctor_set(v___x_2676_, 0, v___x_2691_);
v___x_2700_ = v___x_2676_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v___x_2691_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v_k_2680_);
lean_ctor_set(v_reuseFailAlloc_2701_, 2, v_v_2681_);
lean_ctor_set(v_reuseFailAlloc_2701_, 3, v___y_2693_);
lean_ctor_set(v_reuseFailAlloc_2701_, 4, v___x_2698_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
}
}
}
v___jp_2704_:
{
lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2706_ = lean_nat_add(v___x_2703_, v___y_2705_);
lean_dec(v___y_2705_);
lean_dec(v___x_2703_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v_l_2682_);
lean_ctor_set(v___x_2517_, 3, v_l_2665_);
lean_ctor_set(v___x_2517_, 2, v_v_2664_);
lean_ctor_set(v___x_2517_, 1, v_k_2663_);
lean_ctor_set(v___x_2517_, 0, v___x_2706_);
v___x_2708_ = v___x_2517_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v___x_2706_);
lean_ctor_set(v_reuseFailAlloc_2712_, 1, v_k_2663_);
lean_ctor_set(v_reuseFailAlloc_2712_, 2, v_v_2664_);
lean_ctor_set(v_reuseFailAlloc_2712_, 3, v_l_2665_);
lean_ctor_set(v_reuseFailAlloc_2712_, 4, v_l_2682_);
v___x_2708_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
lean_object* v___x_2709_; 
v___x_2709_ = lean_nat_add(v___x_2660_, v_size_2661_);
if (!lean_is_scalar(v_r_2683_))
{
lean_object* v_size_2710_; 
v_size_2710_ = lean_ctor_get(v_r_2683_, 0);
lean_inc(v_size_2710_);
v___y_2693_ = v___x_2708_;
v___y_2694_ = v___x_2709_;
v___y_2695_ = v_size_2710_;
goto v___jp_2692_;
}
else
{
lean_object* v___x_2711_; 
v___x_2711_ = lean_unsigned_to_nat(0u);
v___y_2693_ = v___x_2708_;
v___y_2694_ = v___x_2709_;
v___y_2695_ = v___x_2711_;
goto v___jp_2692_;
}
}
}
}
}
else
{
lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2726_; 
lean_del_object(v___x_2517_);
v___x_2721_ = lean_nat_add(v___x_2660_, v_size_2662_);
lean_dec(v_size_2662_);
v___x_2722_ = lean_nat_add(v___x_2721_, v_size_2661_);
lean_dec(v___x_2721_);
v___x_2723_ = lean_nat_add(v___x_2660_, v_size_2661_);
v___x_2724_ = lean_nat_add(v___x_2723_, v_size_2679_);
lean_dec(v___x_2723_);
lean_inc_ref(v_r_2515_);
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 4, v_r_2515_);
lean_ctor_set(v___x_2676_, 3, v_r_2666_);
lean_ctor_set(v___x_2676_, 2, v_v_2513_);
lean_ctor_set(v___x_2676_, 1, v_k_2512_);
lean_ctor_set(v___x_2676_, 0, v___x_2724_);
v___x_2726_ = v___x_2676_;
goto v_reusejp_2725_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v___x_2724_);
lean_ctor_set(v_reuseFailAlloc_2739_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2739_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2739_, 3, v_r_2666_);
lean_ctor_set(v_reuseFailAlloc_2739_, 4, v_r_2515_);
v___x_2726_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2725_;
}
v_reusejp_2725_:
{
lean_object* v___x_2728_; uint8_t v_isShared_2729_; uint8_t v_isSharedCheck_2733_; 
v_isSharedCheck_2733_ = !lean_is_exclusive(v_r_2515_);
if (v_isSharedCheck_2733_ == 0)
{
lean_object* v_unused_2734_; lean_object* v_unused_2735_; lean_object* v_unused_2736_; lean_object* v_unused_2737_; lean_object* v_unused_2738_; 
v_unused_2734_ = lean_ctor_get(v_r_2515_, 4);
lean_dec(v_unused_2734_);
v_unused_2735_ = lean_ctor_get(v_r_2515_, 3);
lean_dec(v_unused_2735_);
v_unused_2736_ = lean_ctor_get(v_r_2515_, 2);
lean_dec(v_unused_2736_);
v_unused_2737_ = lean_ctor_get(v_r_2515_, 1);
lean_dec(v_unused_2737_);
v_unused_2738_ = lean_ctor_get(v_r_2515_, 0);
lean_dec(v_unused_2738_);
v___x_2728_ = v_r_2515_;
v_isShared_2729_ = v_isSharedCheck_2733_;
goto v_resetjp_2727_;
}
else
{
lean_dec(v_r_2515_);
v___x_2728_ = lean_box(0);
v_isShared_2729_ = v_isSharedCheck_2733_;
goto v_resetjp_2727_;
}
v_resetjp_2727_:
{
lean_object* v___x_2731_; 
if (v_isShared_2729_ == 0)
{
lean_ctor_set(v___x_2728_, 4, v___x_2726_);
lean_ctor_set(v___x_2728_, 3, v_l_2665_);
lean_ctor_set(v___x_2728_, 2, v_v_2664_);
lean_ctor_set(v___x_2728_, 1, v_k_2663_);
lean_ctor_set(v___x_2728_, 0, v___x_2722_);
v___x_2731_ = v___x_2728_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v___x_2722_);
lean_ctor_set(v_reuseFailAlloc_2732_, 1, v_k_2663_);
lean_ctor_set(v_reuseFailAlloc_2732_, 2, v_v_2664_);
lean_ctor_set(v_reuseFailAlloc_2732_, 3, v_l_2665_);
lean_ctor_set(v_reuseFailAlloc_2732_, 4, v___x_2726_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
return v___x_2731_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2746_; 
v_l_2746_ = lean_ctor_get(v_impl_2659_, 3);
if (!lean_is_scalar(v_l_2746_))
{
lean_object* v_r_2747_; lean_object* v_k_2748_; lean_object* v_v_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2760_; 
lean_inc_ref(v_l_2746_);
v_r_2747_ = lean_ctor_get(v_impl_2659_, 4);
v_k_2748_ = lean_ctor_get(v_impl_2659_, 1);
v_v_2749_ = lean_ctor_get(v_impl_2659_, 2);
v_isSharedCheck_2760_ = !lean_is_exclusive(v_impl_2659_);
if (v_isSharedCheck_2760_ == 0)
{
lean_object* v_unused_2761_; lean_object* v_unused_2762_; 
v_unused_2761_ = lean_ctor_get(v_impl_2659_, 3);
lean_dec(v_unused_2761_);
v_unused_2762_ = lean_ctor_get(v_impl_2659_, 0);
lean_dec(v_unused_2762_);
v___x_2751_ = v_impl_2659_;
v_isShared_2752_ = v_isSharedCheck_2760_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_r_2747_);
lean_inc(v_v_2749_);
lean_inc(v_k_2748_);
lean_dec(v_impl_2659_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2760_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2753_; lean_object* v___x_2755_; 
v___x_2753_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2747_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 3, v_r_2747_);
lean_ctor_set(v___x_2751_, 2, v_v_2513_);
lean_ctor_set(v___x_2751_, 1, v_k_2512_);
lean_ctor_set(v___x_2751_, 0, v___x_2660_);
v___x_2755_ = v___x_2751_;
goto v_reusejp_2754_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v___x_2660_);
lean_ctor_set(v_reuseFailAlloc_2759_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2759_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2759_, 3, v_r_2747_);
lean_ctor_set(v_reuseFailAlloc_2759_, 4, v_r_2747_);
v___x_2755_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2754_;
}
v_reusejp_2754_:
{
lean_object* v___x_2757_; 
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v___x_2755_);
lean_ctor_set(v___x_2517_, 3, v_l_2746_);
lean_ctor_set(v___x_2517_, 2, v_v_2749_);
lean_ctor_set(v___x_2517_, 1, v_k_2748_);
lean_ctor_set(v___x_2517_, 0, v___x_2753_);
v___x_2757_ = v___x_2517_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v___x_2753_);
lean_ctor_set(v_reuseFailAlloc_2758_, 1, v_k_2748_);
lean_ctor_set(v_reuseFailAlloc_2758_, 2, v_v_2749_);
lean_ctor_set(v_reuseFailAlloc_2758_, 3, v_l_2746_);
lean_ctor_set(v_reuseFailAlloc_2758_, 4, v___x_2755_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
return v___x_2757_;
}
}
}
}
else
{
lean_object* v_r_2763_; 
v_r_2763_ = lean_ctor_get(v_impl_2659_, 4);
lean_inc(v_r_2763_);
if (!lean_is_scalar(v_r_2763_))
{
lean_object* v_k_2764_; lean_object* v_v_2765_; lean_object* v___x_2767_; uint8_t v_isShared_2768_; uint8_t v_isSharedCheck_2788_; 
lean_inc(v_l_2746_);
v_k_2764_ = lean_ctor_get(v_impl_2659_, 1);
v_v_2765_ = lean_ctor_get(v_impl_2659_, 2);
v_isSharedCheck_2788_ = !lean_is_exclusive(v_impl_2659_);
if (v_isSharedCheck_2788_ == 0)
{
lean_object* v_unused_2789_; lean_object* v_unused_2790_; lean_object* v_unused_2791_; 
v_unused_2789_ = lean_ctor_get(v_impl_2659_, 4);
lean_dec(v_unused_2789_);
v_unused_2790_ = lean_ctor_get(v_impl_2659_, 3);
lean_dec(v_unused_2790_);
v_unused_2791_ = lean_ctor_get(v_impl_2659_, 0);
lean_dec(v_unused_2791_);
v___x_2767_ = v_impl_2659_;
v_isShared_2768_ = v_isSharedCheck_2788_;
goto v_resetjp_2766_;
}
else
{
lean_inc(v_v_2765_);
lean_inc(v_k_2764_);
lean_dec(v_impl_2659_);
v___x_2767_ = lean_box(0);
v_isShared_2768_ = v_isSharedCheck_2788_;
goto v_resetjp_2766_;
}
v_resetjp_2766_:
{
lean_object* v_k_2769_; lean_object* v_v_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2784_; 
v_k_2769_ = lean_ctor_get(v_r_2763_, 1);
v_v_2770_ = lean_ctor_get(v_r_2763_, 2);
v_isSharedCheck_2784_ = !lean_is_exclusive(v_r_2763_);
if (v_isSharedCheck_2784_ == 0)
{
lean_object* v_unused_2785_; lean_object* v_unused_2786_; lean_object* v_unused_2787_; 
v_unused_2785_ = lean_ctor_get(v_r_2763_, 4);
lean_dec(v_unused_2785_);
v_unused_2786_ = lean_ctor_get(v_r_2763_, 3);
lean_dec(v_unused_2786_);
v_unused_2787_ = lean_ctor_get(v_r_2763_, 0);
lean_dec(v_unused_2787_);
v___x_2772_ = v_r_2763_;
v_isShared_2773_ = v_isSharedCheck_2784_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_v_2770_);
lean_inc(v_k_2769_);
lean_dec(v_r_2763_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2784_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v___x_2774_; lean_object* v___x_2776_; 
v___x_2774_ = lean_unsigned_to_nat(3u);
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 4, v_l_2746_);
lean_ctor_set(v___x_2772_, 3, v_l_2746_);
lean_ctor_set(v___x_2772_, 2, v_v_2765_);
lean_ctor_set(v___x_2772_, 1, v_k_2764_);
lean_ctor_set(v___x_2772_, 0, v___x_2660_);
v___x_2776_ = v___x_2772_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2660_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_k_2764_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_v_2765_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v_l_2746_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v_l_2746_);
v___x_2776_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
lean_object* v___x_2778_; 
if (v_isShared_2768_ == 0)
{
lean_ctor_set(v___x_2767_, 4, v_l_2746_);
lean_ctor_set(v___x_2767_, 2, v_v_2513_);
lean_ctor_set(v___x_2767_, 1, v_k_2512_);
lean_ctor_set(v___x_2767_, 0, v___x_2660_);
v___x_2778_ = v___x_2767_;
goto v_reusejp_2777_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2660_);
lean_ctor_set(v_reuseFailAlloc_2782_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2782_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2782_, 3, v_l_2746_);
lean_ctor_set(v_reuseFailAlloc_2782_, 4, v_l_2746_);
v___x_2778_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2777_;
}
v_reusejp_2777_:
{
lean_object* v___x_2780_; 
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v___x_2778_);
lean_ctor_set(v___x_2517_, 3, v___x_2776_);
lean_ctor_set(v___x_2517_, 2, v_v_2770_);
lean_ctor_set(v___x_2517_, 1, v_k_2769_);
lean_ctor_set(v___x_2517_, 0, v___x_2774_);
v___x_2780_ = v___x_2517_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v___x_2774_);
lean_ctor_set(v_reuseFailAlloc_2781_, 1, v_k_2769_);
lean_ctor_set(v_reuseFailAlloc_2781_, 2, v_v_2770_);
lean_ctor_set(v_reuseFailAlloc_2781_, 3, v___x_2776_);
lean_ctor_set(v_reuseFailAlloc_2781_, 4, v___x_2778_);
v___x_2780_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
return v___x_2780_;
}
}
}
}
}
}
else
{
lean_object* v___x_2792_; lean_object* v___x_2794_; 
v___x_2792_ = lean_unsigned_to_nat(2u);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v_r_2763_);
lean_ctor_set(v___x_2517_, 3, v_impl_2659_);
lean_ctor_set(v___x_2517_, 0, v___x_2792_);
v___x_2794_ = v___x_2517_;
goto v_reusejp_2793_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v___x_2792_);
lean_ctor_set(v_reuseFailAlloc_2795_, 1, v_k_2512_);
lean_ctor_set(v_reuseFailAlloc_2795_, 2, v_v_2513_);
lean_ctor_set(v_reuseFailAlloc_2795_, 3, v_impl_2659_);
lean_ctor_set(v_reuseFailAlloc_2795_, 4, v_r_2763_);
v___x_2794_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2793_;
}
v_reusejp_2793_:
{
return v___x_2794_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2797_; lean_object* v___x_2798_; 
v___x_2797_ = lean_unsigned_to_nat(1u);
v___x_2798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2798_, 0, v___x_2797_);
lean_ctor_set(v___x_2798_, 1, v_k_2508_);
lean_ctor_set(v___x_2798_, 2, v_v_2509_);
lean_ctor_set(v___x_2798_, 3, v_t_2510_);
lean_ctor_set(v___x_2798_, 4, v_t_2510_);
return v___x_2798_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(lean_object* v_e_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_){
_start:
{
lean_object* v___x_2812_; 
v___x_2812_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_2799_, v_a_2808_);
if (lean_ptr_tag(v___x_2812_) == 0)
{
lean_object* v_a_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2943_; 
v_a_2813_ = lean_ctor_get(v___x_2812_, 0);
v_isSharedCheck_2943_ = !lean_is_exclusive(v___x_2812_);
if (v_isSharedCheck_2943_ == 0)
{
v___x_2815_ = v___x_2812_;
v_isShared_2816_ = v_isSharedCheck_2943_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_a_2813_);
lean_dec(v___x_2812_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2943_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
if (lean_obj_tag(v_a_2813_) == 1)
{
lean_object* v_val_2817_; lean_object* v_a_2818_; lean_object* v_b_2819_; uint8_t v_isEq_2820_; uint8_t v_isNat_2821_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v_fst_2847_; lean_object* v_snd_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2859_; 
v_val_2817_ = lean_ctor_get(v_a_2813_, 0);
lean_inc(v_val_2817_);
lean_dec_ref_known(v_a_2813_, 1);
v_a_2818_ = lean_ctor_get(v_val_2817_, 0);
lean_inc_ref(v_a_2818_);
v_b_2819_ = lean_ctor_get(v_val_2817_, 1);
lean_inc_ref(v_b_2819_);
v_isEq_2820_ = lean_ctor_get_uint8(v_val_2817_, sizeof(void*)*2);
v_isNat_2821_ = lean_ctor_get_uint8(v_val_2817_, sizeof(void*)*2 + 1);
lean_dec(v_val_2817_);
if (v_isNat_2821_ == 0)
{
v_fst_2847_ = v_a_2818_;
v_snd_2848_ = v_b_2819_;
v___y_2849_ = v_a_2800_;
v___y_2850_ = v_a_2801_;
v___y_2851_ = v_a_2802_;
v___y_2852_ = v_a_2803_;
v___y_2853_ = v_a_2804_;
v___y_2854_ = v_a_2805_;
v___y_2855_ = v_a_2806_;
v___y_2856_ = v_a_2807_;
v___y_2857_ = v_a_2808_;
v___y_2858_ = v_a_2809_;
v___y_2859_ = v_a_2810_;
goto v___jp_2846_;
}
else
{
lean_object* v___x_2899_; 
v___x_2899_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_a_2818_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_);
if (lean_ptr_tag(v___x_2899_) == 0)
{
lean_object* v_a_2900_; lean_object* v___x_2901_; 
v_a_2900_ = lean_ctor_get(v___x_2899_, 0);
lean_inc(v_a_2900_);
lean_dec_ref_known(v___x_2899_, 1);
v___x_2901_ = l_Lean_Meta_Sym_shareCommon(v_a_2900_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_);
if (lean_ptr_tag(v___x_2901_) == 0)
{
lean_object* v_a_2902_; lean_object* v___x_2903_; 
v_a_2902_ = lean_ctor_get(v___x_2901_, 0);
lean_inc(v_a_2902_);
lean_dec_ref_known(v___x_2901_, 1);
v___x_2903_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_b_2819_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_);
if (lean_ptr_tag(v___x_2903_) == 0)
{
lean_object* v_a_2904_; lean_object* v___x_2905_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 0);
lean_inc(v_a_2904_);
lean_dec_ref_known(v___x_2903_, 1);
v___x_2905_ = l_Lean_Meta_Sym_shareCommon(v_a_2904_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_);
if (lean_ptr_tag(v___x_2905_) == 0)
{
lean_object* v_a_2906_; 
v_a_2906_ = lean_ctor_get(v___x_2905_, 0);
lean_inc(v_a_2906_);
lean_dec_ref_known(v___x_2905_, 1);
v_fst_2847_ = v_a_2902_;
v_snd_2848_ = v_a_2906_;
v___y_2849_ = v_a_2800_;
v___y_2850_ = v_a_2801_;
v___y_2851_ = v_a_2802_;
v___y_2852_ = v_a_2803_;
v___y_2853_ = v_a_2804_;
v___y_2854_ = v_a_2805_;
v___y_2855_ = v_a_2806_;
v___y_2856_ = v_a_2807_;
v___y_2857_ = v_a_2808_;
v___y_2858_ = v_a_2809_;
v___y_2859_ = v_a_2810_;
goto v___jp_2846_;
}
else
{
lean_object* v_a_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2914_; 
lean_dec(v_a_2902_);
lean_del_object(v___x_2815_);
v_a_2907_ = lean_ctor_get(v___x_2905_, 0);
v_isSharedCheck_2914_ = !lean_is_exclusive(v___x_2905_);
if (v_isSharedCheck_2914_ == 0)
{
v___x_2909_ = v___x_2905_;
v_isShared_2910_ = v_isSharedCheck_2914_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_a_2907_);
lean_dec(v___x_2905_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2914_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2912_; 
if (v_isShared_2910_ == 0)
{
v___x_2912_ = v___x_2909_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2913_; 
v_reuseFailAlloc_2913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2913_, 0, v_a_2907_);
v___x_2912_ = v_reuseFailAlloc_2913_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
return v___x_2912_;
}
}
}
}
else
{
lean_object* v_a_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2922_; 
lean_dec(v_a_2902_);
lean_del_object(v___x_2815_);
v_a_2915_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2917_ = v___x_2903_;
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_a_2915_);
lean_dec(v___x_2903_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2920_; 
if (v_isShared_2918_ == 0)
{
v___x_2920_ = v___x_2917_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v_a_2915_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
return v___x_2920_;
}
}
}
}
else
{
lean_object* v_a_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_2930_; 
lean_dec_ref(v_b_2819_);
lean_del_object(v___x_2815_);
v_a_2923_ = lean_ctor_get(v___x_2901_, 0);
v_isSharedCheck_2930_ = !lean_is_exclusive(v___x_2901_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2925_ = v___x_2901_;
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_a_2923_);
lean_dec(v___x_2901_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v___x_2928_; 
if (v_isShared_2926_ == 0)
{
v___x_2928_ = v___x_2925_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v_a_2923_);
v___x_2928_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
return v___x_2928_;
}
}
}
}
else
{
lean_object* v_a_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2938_; 
lean_dec_ref(v_b_2819_);
lean_del_object(v___x_2815_);
v_a_2931_ = lean_ctor_get(v___x_2899_, 0);
v_isSharedCheck_2938_ = !lean_is_exclusive(v___x_2899_);
if (v_isSharedCheck_2938_ == 0)
{
v___x_2933_ = v___x_2899_;
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_a_2931_);
lean_dec(v___x_2899_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v___x_2936_; 
if (v_isShared_2934_ == 0)
{
v___x_2936_ = v___x_2933_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v_a_2931_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
}
v___jp_2822_:
{
if (v_isEq_2820_ == 0)
{
lean_object* v___x_2827_; 
lean_dec_ref(v___y_2824_);
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 0, v___y_2825_);
v___x_2827_ = v___x_2815_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v___y_2825_);
v___x_2827_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
return v___x_2827_;
}
}
else
{
lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v_a_2832_; lean_object* v___x_2834_; uint8_t v_isShared_2835_; uint8_t v_isSharedCheck_2845_; 
lean_del_object(v___x_2815_);
v___x_2829_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
v___x_2830_ = l_Int_Internal_Linear_Poly_mul(v___y_2824_, v___x_2829_);
v___x_2831_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2830_, v___y_2823_);
v_a_2832_ = lean_ctor_get(v___x_2831_, 0);
v_isSharedCheck_2845_ = !lean_is_exclusive(v___x_2831_);
if (v_isSharedCheck_2845_ == 0)
{
v___x_2834_ = v___x_2831_;
v_isShared_2835_ = v_isSharedCheck_2845_;
goto v_resetjp_2833_;
}
else
{
lean_inc(v_a_2832_);
lean_dec(v___x_2831_);
v___x_2834_ = lean_box(0);
v_isShared_2835_ = v_isSharedCheck_2845_;
goto v_resetjp_2833_;
}
v_resetjp_2833_:
{
uint8_t v___x_2836_; 
v___x_2836_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_a_2832_, v___y_2825_);
if (v___x_2836_ == 0)
{
lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2840_; 
v___x_2837_ = lean_box(0);
v___x_2838_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_a_2832_, v___x_2837_, v___y_2825_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 0, v___x_2838_);
v___x_2840_ = v___x_2834_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v___x_2838_);
v___x_2840_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
return v___x_2840_;
}
}
else
{
lean_object* v___x_2843_; 
lean_dec(v_a_2832_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 0, v___y_2825_);
v___x_2843_ = v___x_2834_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v___y_2825_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
}
}
}
v___jp_2846_:
{
lean_object* v___x_2860_; 
v___x_2860_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_fst_2847_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_);
if (lean_ptr_tag(v___x_2860_) == 0)
{
lean_object* v_a_2861_; lean_object* v___x_2862_; 
v_a_2861_ = lean_ctor_get(v___x_2860_, 0);
lean_inc(v_a_2861_);
lean_dec_ref_known(v___x_2860_, 1);
v___x_2862_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_snd_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_);
if (lean_ptr_tag(v___x_2862_) == 0)
{
lean_object* v_a_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2882_; 
v_a_2863_ = lean_ctor_get(v___x_2862_, 0);
v_isSharedCheck_2882_ = !lean_is_exclusive(v___x_2862_);
if (v_isSharedCheck_2882_ == 0)
{
v___x_2865_ = v___x_2862_;
v_isShared_2866_ = v_isSharedCheck_2882_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_a_2863_);
lean_dec(v___x_2862_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2882_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2867_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2867_, 0, v_a_2861_);
lean_ctor_set(v___x_2867_, 1, v_a_2863_);
v___x_2868_ = l_Int_Internal_Linear_Expr_norm(v___x_2867_);
lean_dec_ref_known(v___x_2867_, 2);
v___x_2869_ = l_Int_Internal_Linear_Poly_getConst(v___x_2868_);
v___x_2870_ = lean_int_neg(v___x_2869_);
lean_dec(v___x_2869_);
v___x_2871_ = l_Int_Internal_Linear_Poly_addConst(v___x_2868_, v___x_2870_);
lean_dec(v___x_2870_);
if (lean_ptr_tag(v___x_2871_) == 0)
{
lean_object* v___x_2872_; lean_object* v___x_2874_; 
lean_dec_ref_known(v___x_2871_, 1);
lean_del_object(v___x_2815_);
v___x_2872_ = lean_box(1);
if (v_isShared_2866_ == 0)
{
lean_ctor_set(v___x_2865_, 0, v___x_2872_);
v___x_2874_ = v___x_2865_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v___x_2872_);
v___x_2874_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
return v___x_2874_;
}
}
else
{
lean_object* v___x_2876_; lean_object* v_a_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; 
lean_del_object(v___x_2865_);
lean_inc_ref(v___x_2871_);
v___x_2876_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2871_, v___y_2849_);
v_a_2877_ = lean_ctor_get(v___x_2876_, 0);
lean_inc(v_a_2877_);
lean_dec_ref(v___x_2876_);
v___x_2878_ = lean_box(1);
v___x_2879_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_a_2877_, v___x_2878_);
if (v___x_2879_ == 0)
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = lean_box(0);
v___x_2881_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_a_2877_, v___x_2880_, v___x_2878_);
v___y_2823_ = v___y_2849_;
v___y_2824_ = v___x_2871_;
v___y_2825_ = v___x_2881_;
goto v___jp_2822_;
}
else
{
lean_dec(v_a_2877_);
v___y_2823_ = v___y_2849_;
v___y_2824_ = v___x_2871_;
v___y_2825_ = v___x_2878_;
goto v___jp_2822_;
}
}
}
}
else
{
lean_object* v_a_2883_; lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_2890_; 
lean_dec(v_a_2861_);
lean_del_object(v___x_2815_);
v_a_2883_ = lean_ctor_get(v___x_2862_, 0);
v_isSharedCheck_2890_ = !lean_is_exclusive(v___x_2862_);
if (v_isSharedCheck_2890_ == 0)
{
v___x_2885_ = v___x_2862_;
v_isShared_2886_ = v_isSharedCheck_2890_;
goto v_resetjp_2884_;
}
else
{
lean_inc(v_a_2883_);
lean_dec(v___x_2862_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_2890_;
goto v_resetjp_2884_;
}
v_resetjp_2884_:
{
lean_object* v___x_2888_; 
if (v_isShared_2886_ == 0)
{
v___x_2888_ = v___x_2885_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2889_; 
v_reuseFailAlloc_2889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2889_, 0, v_a_2883_);
v___x_2888_ = v_reuseFailAlloc_2889_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
return v___x_2888_;
}
}
}
}
else
{
lean_object* v_a_2891_; lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_2898_; 
lean_dec_ref(v_snd_2848_);
lean_del_object(v___x_2815_);
v_a_2891_ = lean_ctor_get(v___x_2860_, 0);
v_isSharedCheck_2898_ = !lean_is_exclusive(v___x_2860_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2893_ = v___x_2860_;
v_isShared_2894_ = v_isSharedCheck_2898_;
goto v_resetjp_2892_;
}
else
{
lean_inc(v_a_2891_);
lean_dec(v___x_2860_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_2898_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
lean_object* v___x_2896_; 
if (v_isShared_2894_ == 0)
{
v___x_2896_ = v___x_2893_;
goto v_reusejp_2895_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v_a_2891_);
v___x_2896_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2895_;
}
v_reusejp_2895_:
{
return v___x_2896_;
}
}
}
}
}
else
{
lean_object* v___x_2939_; lean_object* v___x_2941_; 
lean_dec(v_a_2813_);
v___x_2939_ = lean_box(1);
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 0, v___x_2939_);
v___x_2941_ = v___x_2815_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v___x_2939_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
}
else
{
lean_object* v_a_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2951_; 
v_a_2944_ = lean_ctor_get(v___x_2812_, 0);
v_isSharedCheck_2951_ = !lean_is_exclusive(v___x_2812_);
if (v_isSharedCheck_2951_ == 0)
{
v___x_2946_ = v___x_2812_;
v_isShared_2947_ = v_isSharedCheck_2951_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_a_2944_);
lean_dec(v___x_2812_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2951_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___x_2949_; 
if (v_isShared_2947_ == 0)
{
v___x_2949_ = v___x_2946_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v_a_2944_);
v___x_2949_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
return v___x_2949_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed(lean_object* v_e_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_, lean_object* v_a_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_){
_start:
{
lean_object* v_res_2965_; 
v_res_2965_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(v_e_2952_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_);
lean_dec(v_a_2963_);
lean_dec_ref(v_a_2962_);
lean_dec(v_a_2961_);
lean_dec_ref(v_a_2960_);
lean_dec(v_a_2959_);
lean_dec_ref(v_a_2958_);
lean_dec(v_a_2957_);
lean_dec_ref(v_a_2956_);
lean_dec(v_a_2955_);
lean_dec(v_a_2954_);
lean_dec(v_a_2953_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(lean_object* v_e_2966_, lean_object* v_generation_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_){
_start:
{
lean_object* v___x_2980_; 
v___x_2980_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2966_, v___y_2968_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___boxed(lean_object* v_e_2981_, lean_object* v_generation_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v_res_2995_; 
v_res_2995_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(v_e_2981_, v_generation_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
lean_dec(v___y_2993_);
lean_dec_ref(v___y_2992_);
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec(v___y_2987_);
lean_dec_ref(v___y_2986_);
lean_dec(v___y_2985_);
lean_dec(v___y_2984_);
lean_dec(v___y_2983_);
lean_dec(v_generation_2982_);
return v_res_2995_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(lean_object* v_00_u03b2_2996_, lean_object* v_k_2997_, lean_object* v_t_2998_){
_start:
{
uint8_t v___x_2999_; 
v___x_2999_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2997_, v_t_2998_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___boxed(lean_object* v_00_u03b2_3000_, lean_object* v_k_3001_, lean_object* v_t_3002_){
_start:
{
uint8_t v_res_3003_; lean_object* v_r_3004_; 
v_res_3003_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(v_00_u03b2_3000_, v_k_3001_, v_t_3002_);
lean_dec(v_t_3002_);
lean_dec(v_k_3001_);
v_r_3004_ = lean_box(v_res_3003_);
return v_r_3004_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2(lean_object* v_00_u03b2_3005_, lean_object* v_k_3006_, lean_object* v_v_3007_, lean_object* v_t_3008_, lean_object* v_hl_3009_){
_start:
{
lean_object* v___x_3010_; 
v___x_3010_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_3006_, v_v_3007_, v_t_3008_);
return v___x_3010_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(lean_object* v_x_3011_, lean_object* v_y_3012_){
_start:
{
uint8_t v___x_3013_; 
v___x_3013_ = lean_nat_dec_lt(v_x_3011_, v_y_3012_);
if (v___x_3013_ == 0)
{
uint8_t v___x_3014_; 
v___x_3014_ = lean_nat_dec_eq(v_x_3011_, v_y_3012_);
if (v___x_3014_ == 0)
{
uint8_t v___x_3015_; 
v___x_3015_ = 2;
return v___x_3015_;
}
else
{
uint8_t v___x_3016_; 
v___x_3016_ = 1;
return v___x_3016_;
}
}
else
{
uint8_t v___x_3017_; 
v___x_3017_ = 0;
return v___x_3017_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed(lean_object* v_x_3018_, lean_object* v_y_3019_){
_start:
{
uint8_t v_res_3020_; lean_object* v_r_3021_; 
v_res_3020_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(v_x_3018_, v_y_3019_);
lean_dec(v_y_3019_);
lean_dec(v_x_3018_);
v_r_3021_ = lean_box(v_res_3020_);
return v_r_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1(lean_object* v___f_3022_, lean_object* v_x1_3023_, lean_object* v_x2_3024_){
_start:
{
lean_object* v___x_3025_; 
v___x_3025_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___f_3022_, v_x1_3023_, v_x2_3024_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3(lean_object* v___f_3026_, lean_object* v_x1_3027_, lean_object* v_x2_3028_){
_start:
{
lean_object* v___x_3029_; 
v___x_3029_ = l_Std_DTreeMap_Internal_Impl_inter___at___00Std_DTreeMap_inter_spec__0___redArg(v___f_3026_, v_x1_3027_, v_x2_3028_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2(lean_object* v_supported_3032_, lean_object* v_sub_3033_){
_start:
{
lean_object* v___x_3034_; uint8_t v___x_3035_; 
v___x_3034_ = lean_apply_1(v_supported_3032_, v_sub_3033_);
v___x_3035_ = lean_unbox(v___x_3034_);
if (v___x_3035_ == 0)
{
lean_object* v___x_3036_; 
v___x_3036_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0));
return v___x_3036_;
}
else
{
lean_object* v___x_3037_; 
v___x_3037_ = lean_box(0);
return v___x_3037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(lean_object* v_x_3038_){
_start:
{
lean_object* v___x_3039_; 
v___x_3039_ = lean_box(0);
return v___x_3039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed(lean_object* v_x_3040_){
_start:
{
lean_object* v_res_3041_; 
v_res_3041_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(v_x_3040_);
lean_dec_ref(v_x_3040_);
return v_res_3041_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_a_3042_, lean_object* v_x_3043_){
_start:
{
if (!lean_is_scalar(v_x_3043_))
{
lean_object* v_key_3045_; lean_object* v_value_3046_; lean_object* v_tail_3047_; uint8_t v___x_3048_; 
v_key_3045_ = lean_ctor_get(v_x_3043_, 0);
v_value_3046_ = lean_ctor_get(v_x_3043_, 1);
v_tail_3047_ = lean_ctor_get(v_x_3043_, 2);
v___x_3048_ = l_Lean_ExprStructEq_beq(v_key_3045_, v_a_3042_);
if (v___x_3048_ == 0)
{
v_x_3043_ = v_tail_3047_;
goto _start;
}
else
{
lean_object* v___x_3050_; 
lean_inc(v_value_3046_);
v___x_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3050_, 0, v_value_3046_);
return v___x_3050_;
}
}
else
{
lean_object* v___x_3044_; 
v___x_3044_ = lean_box(0);
return v___x_3044_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_a_3051_, lean_object* v_x_3052_){
_start:
{
lean_object* v_res_3053_; 
v_res_3053_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3051_, v_x_3052_);
lean_dec(v_x_3052_);
lean_dec_ref(v_a_3051_);
return v_res_3053_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(lean_object* v_m_3054_, lean_object* v_a_3055_){
_start:
{
lean_object* v_buckets_3056_; lean_object* v___x_3057_; uint64_t v___x_3058_; uint64_t v___x_3059_; uint64_t v___x_3060_; uint64_t v_fold_3061_; uint64_t v___x_3062_; uint64_t v___x_3063_; uint64_t v___x_3064_; size_t v___x_3065_; size_t v___x_3066_; size_t v___x_3067_; size_t v___x_3068_; size_t v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; 
v_buckets_3056_ = lean_ctor_get(v_m_3054_, 1);
v___x_3057_ = lean_array_get_size(v_buckets_3056_);
v___x_3058_ = l_Lean_ExprStructEq_hash(v_a_3055_);
v___x_3059_ = 32ULL;
v___x_3060_ = lean_uint64_shift_right(v___x_3058_, v___x_3059_);
v_fold_3061_ = lean_uint64_xor(v___x_3058_, v___x_3060_);
v___x_3062_ = 16ULL;
v___x_3063_ = lean_uint64_shift_right(v_fold_3061_, v___x_3062_);
v___x_3064_ = lean_uint64_xor(v_fold_3061_, v___x_3063_);
v___x_3065_ = lean_uint64_to_usize(v___x_3064_);
v___x_3066_ = lean_usize_of_nat(v___x_3057_);
v___x_3067_ = ((size_t)1ULL);
v___x_3068_ = lean_usize_sub(v___x_3066_, v___x_3067_);
v___x_3069_ = lean_usize_land(v___x_3065_, v___x_3068_);
v___x_3070_ = lean_array_uget_borrowed(v_buckets_3056_, v___x_3069_);
v___x_3071_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3055_, v___x_3070_);
return v___x_3071_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_3072_, lean_object* v_a_3073_){
_start:
{
lean_object* v_res_3074_; 
v_res_3074_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3072_, v_a_3073_);
lean_dec_ref(v_a_3073_);
lean_dec_ref(v_m_3072_);
return v_res_3074_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_3075_, lean_object* v_x_3076_){
_start:
{
if (!lean_is_scalar(v_x_3076_))
{
lean_object* v_key_3078_; lean_object* v_tail_3079_; uint8_t v___x_3080_; 
v_key_3078_ = lean_ctor_get(v_x_3076_, 0);
v_tail_3079_ = lean_ctor_get(v_x_3076_, 2);
v___x_3080_ = l_Lean_ExprStructEq_beq(v_key_3078_, v_a_3075_);
if (v___x_3080_ == 0)
{
v_x_3076_ = v_tail_3079_;
goto _start;
}
else
{
return v___x_3080_;
}
}
else
{
uint8_t v___x_3077_; 
v___x_3077_ = 0;
return v___x_3077_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_3082_, lean_object* v_x_3083_){
_start:
{
uint8_t v_res_3084_; lean_object* v_r_3085_; 
v_res_3084_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3082_, v_x_3083_);
lean_dec(v_x_3083_);
lean_dec_ref(v_a_3082_);
v_r_3085_ = lean_box(v_res_3084_);
return v_r_3085_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_3086_, lean_object* v_x_3087_){
_start:
{
if (!lean_is_scalar(v_x_3087_))
{
lean_object* v_key_3088_; lean_object* v_value_3089_; lean_object* v_tail_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3113_; 
v_key_3088_ = lean_ctor_get(v_x_3087_, 0);
v_value_3089_ = lean_ctor_get(v_x_3087_, 1);
v_tail_3090_ = lean_ctor_get(v_x_3087_, 2);
v_isSharedCheck_3113_ = !lean_is_exclusive(v_x_3087_);
if (v_isSharedCheck_3113_ == 0)
{
v___x_3092_ = v_x_3087_;
v_isShared_3093_ = v_isSharedCheck_3113_;
goto v_resetjp_3091_;
}
else
{
lean_inc(v_tail_3090_);
lean_inc(v_value_3089_);
lean_inc(v_key_3088_);
lean_dec(v_x_3087_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3113_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v___x_3094_; uint64_t v___x_3095_; uint64_t v___x_3096_; uint64_t v___x_3097_; uint64_t v_fold_3098_; uint64_t v___x_3099_; uint64_t v___x_3100_; uint64_t v___x_3101_; size_t v___x_3102_; size_t v___x_3103_; size_t v___x_3104_; size_t v___x_3105_; size_t v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3109_; 
v___x_3094_ = lean_array_get_size(v_x_3086_);
v___x_3095_ = l_Lean_ExprStructEq_hash(v_key_3088_);
v___x_3096_ = 32ULL;
v___x_3097_ = lean_uint64_shift_right(v___x_3095_, v___x_3096_);
v_fold_3098_ = lean_uint64_xor(v___x_3095_, v___x_3097_);
v___x_3099_ = 16ULL;
v___x_3100_ = lean_uint64_shift_right(v_fold_3098_, v___x_3099_);
v___x_3101_ = lean_uint64_xor(v_fold_3098_, v___x_3100_);
v___x_3102_ = lean_uint64_to_usize(v___x_3101_);
v___x_3103_ = lean_usize_of_nat(v___x_3094_);
v___x_3104_ = ((size_t)1ULL);
v___x_3105_ = lean_usize_sub(v___x_3103_, v___x_3104_);
v___x_3106_ = lean_usize_land(v___x_3102_, v___x_3105_);
v___x_3107_ = lean_array_uget_borrowed(v_x_3086_, v___x_3106_);
lean_inc(v___x_3107_);
if (v_isShared_3093_ == 0)
{
lean_ctor_set(v___x_3092_, 2, v___x_3107_);
v___x_3109_ = v___x_3092_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v_key_3088_);
lean_ctor_set(v_reuseFailAlloc_3112_, 1, v_value_3089_);
lean_ctor_set(v_reuseFailAlloc_3112_, 2, v___x_3107_);
v___x_3109_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
lean_object* v___x_3110_; 
v___x_3110_ = lean_array_uset(v_x_3086_, v___x_3106_, v___x_3109_);
v_x_3086_ = v___x_3110_;
v_x_3087_ = v_tail_3090_;
goto _start;
}
}
}
else
{
return v_x_3086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object* v_i_3114_, lean_object* v_source_3115_, lean_object* v_target_3116_){
_start:
{
lean_object* v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = lean_array_get_size(v_source_3115_);
v___x_3118_ = lean_nat_dec_lt(v_i_3114_, v___x_3117_);
if (v___x_3118_ == 0)
{
lean_dec_ref(v_source_3115_);
lean_dec(v_i_3114_);
return v_target_3116_;
}
else
{
lean_object* v_xs_3119_; lean_object* v_es_3120_; lean_object* v___x_3121_; lean_object* v_source_3122_; lean_object* v_target_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; 
v_xs_3119_ = lean_ensure_exclusive_array(v_source_3115_);
v_es_3120_ = lean_array_fget_borrowed(v_xs_3119_, v_i_3114_);
v___x_3121_ = lean_box(0);
v_source_3122_ = lean_array_fset_exclusive_no_dec(v_xs_3119_, v_i_3114_, v___x_3121_);
v_target_3123_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_target_3116_, v_es_3120_);
v___x_3124_ = lean_unsigned_to_nat(1u);
v___x_3125_ = lean_nat_add(v_i_3114_, v___x_3124_);
lean_dec(v_i_3114_);
v_i_3114_ = v___x_3125_;
v_source_3115_ = v_source_3122_;
v_target_3116_ = v_target_3123_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_data_3127_){
_start:
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v_nbuckets_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3128_ = lean_array_get_size(v_data_3127_);
v___x_3129_ = lean_unsigned_to_nat(2u);
v_nbuckets_3130_ = lean_nat_mul(v___x_3128_, v___x_3129_);
v___x_3131_ = lean_unsigned_to_nat(0u);
v___x_3132_ = lean_box(0);
v___x_3133_ = lean_mk_array(v_nbuckets_3130_, v___x_3132_);
v___x_3134_ = lean_array_propagate_mark(v_data_3127_, v___x_3133_);
v___x_3135_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v___x_3131_, v_data_3127_, v___x_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_a_3136_, lean_object* v_b_3137_, lean_object* v_x_3138_){
_start:
{
if (!lean_is_scalar(v_x_3138_))
{
lean_object* v_key_3139_; lean_object* v_value_3140_; lean_object* v_tail_3141_; lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3153_; 
v_key_3139_ = lean_ctor_get(v_x_3138_, 0);
v_value_3140_ = lean_ctor_get(v_x_3138_, 1);
v_tail_3141_ = lean_ctor_get(v_x_3138_, 2);
v_isSharedCheck_3153_ = !lean_is_exclusive(v_x_3138_);
if (v_isSharedCheck_3153_ == 0)
{
v___x_3143_ = v_x_3138_;
v_isShared_3144_ = v_isSharedCheck_3153_;
goto v_resetjp_3142_;
}
else
{
lean_inc(v_tail_3141_);
lean_inc(v_value_3140_);
lean_inc(v_key_3139_);
lean_dec(v_x_3138_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3153_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
uint8_t v___x_3145_; 
v___x_3145_ = l_Lean_ExprStructEq_beq(v_key_3139_, v_a_3136_);
if (v___x_3145_ == 0)
{
lean_object* v___x_3146_; lean_object* v___x_3148_; 
v___x_3146_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3136_, v_b_3137_, v_tail_3141_);
if (v_isShared_3144_ == 0)
{
lean_ctor_set(v___x_3143_, 2, v___x_3146_);
v___x_3148_ = v___x_3143_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v_key_3139_);
lean_ctor_set(v_reuseFailAlloc_3149_, 1, v_value_3140_);
lean_ctor_set(v_reuseFailAlloc_3149_, 2, v___x_3146_);
v___x_3148_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
return v___x_3148_;
}
}
else
{
lean_object* v___x_3151_; 
lean_dec(v_value_3140_);
lean_dec(v_key_3139_);
if (v_isShared_3144_ == 0)
{
lean_ctor_set(v___x_3143_, 1, v_b_3137_);
lean_ctor_set(v___x_3143_, 0, v_a_3136_);
v___x_3151_ = v___x_3143_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_a_3136_);
lean_ctor_set(v_reuseFailAlloc_3152_, 1, v_b_3137_);
lean_ctor_set(v_reuseFailAlloc_3152_, 2, v_tail_3141_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
}
}
else
{
lean_dec(v_b_3137_);
lean_dec_ref(v_a_3136_);
return v_x_3138_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(lean_object* v_m_3154_, lean_object* v_a_3155_, lean_object* v_b_3156_){
_start:
{
lean_object* v_size_3157_; lean_object* v_buckets_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3201_; 
v_size_3157_ = lean_ctor_get(v_m_3154_, 0);
v_buckets_3158_ = lean_ctor_get(v_m_3154_, 1);
v_isSharedCheck_3201_ = !lean_is_exclusive(v_m_3154_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3160_ = v_m_3154_;
v_isShared_3161_ = v_isSharedCheck_3201_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_buckets_3158_);
lean_inc(v_size_3157_);
lean_dec(v_m_3154_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3201_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v___x_3162_; uint64_t v___x_3163_; uint64_t v___x_3164_; uint64_t v___x_3165_; uint64_t v_fold_3166_; uint64_t v___x_3167_; uint64_t v___x_3168_; uint64_t v___x_3169_; size_t v___x_3170_; size_t v___x_3171_; size_t v___x_3172_; size_t v___x_3173_; size_t v___x_3174_; lean_object* v_bkt_3175_; uint8_t v___x_3176_; 
v___x_3162_ = lean_array_get_size(v_buckets_3158_);
v___x_3163_ = l_Lean_ExprStructEq_hash(v_a_3155_);
v___x_3164_ = 32ULL;
v___x_3165_ = lean_uint64_shift_right(v___x_3163_, v___x_3164_);
v_fold_3166_ = lean_uint64_xor(v___x_3163_, v___x_3165_);
v___x_3167_ = 16ULL;
v___x_3168_ = lean_uint64_shift_right(v_fold_3166_, v___x_3167_);
v___x_3169_ = lean_uint64_xor(v_fold_3166_, v___x_3168_);
v___x_3170_ = lean_uint64_to_usize(v___x_3169_);
v___x_3171_ = lean_usize_of_nat(v___x_3162_);
v___x_3172_ = ((size_t)1ULL);
v___x_3173_ = lean_usize_sub(v___x_3171_, v___x_3172_);
v___x_3174_ = lean_usize_land(v___x_3170_, v___x_3173_);
v_bkt_3175_ = lean_array_uget_borrowed(v_buckets_3158_, v___x_3174_);
v___x_3176_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3155_, v_bkt_3175_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; lean_object* v_size_x27_3178_; lean_object* v___x_3179_; lean_object* v_buckets_x27_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; uint8_t v___x_3186_; 
v___x_3177_ = lean_unsigned_to_nat(1u);
v_size_x27_3178_ = lean_nat_add(v_size_3157_, v___x_3177_);
lean_dec(v_size_3157_);
lean_inc(v_bkt_3175_);
v___x_3179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3179_, 0, v_a_3155_);
lean_ctor_set(v___x_3179_, 1, v_b_3156_);
lean_ctor_set(v___x_3179_, 2, v_bkt_3175_);
v_buckets_x27_3180_ = lean_array_uset(v_buckets_3158_, v___x_3174_, v___x_3179_);
v___x_3181_ = lean_unsigned_to_nat(4u);
v___x_3182_ = lean_nat_mul(v_size_x27_3178_, v___x_3181_);
v___x_3183_ = lean_unsigned_to_nat(3u);
v___x_3184_ = lean_nat_div(v___x_3182_, v___x_3183_);
lean_dec(v___x_3182_);
v___x_3185_ = lean_array_get_size(v_buckets_x27_3180_);
v___x_3186_ = lean_nat_dec_le(v___x_3184_, v___x_3185_);
lean_dec(v___x_3184_);
if (v___x_3186_ == 0)
{
lean_object* v_val_3187_; lean_object* v___x_3189_; 
v_val_3187_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_buckets_x27_3180_);
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 1, v_val_3187_);
lean_ctor_set(v___x_3160_, 0, v_size_x27_3178_);
v___x_3189_ = v___x_3160_;
goto v_reusejp_3188_;
}
else
{
lean_object* v_reuseFailAlloc_3190_; 
v_reuseFailAlloc_3190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3190_, 0, v_size_x27_3178_);
lean_ctor_set(v_reuseFailAlloc_3190_, 1, v_val_3187_);
v___x_3189_ = v_reuseFailAlloc_3190_;
goto v_reusejp_3188_;
}
v_reusejp_3188_:
{
return v___x_3189_;
}
}
else
{
lean_object* v___x_3192_; 
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 1, v_buckets_x27_3180_);
lean_ctor_set(v___x_3160_, 0, v_size_x27_3178_);
v___x_3192_ = v___x_3160_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_size_x27_3178_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v_buckets_x27_3180_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
return v___x_3192_;
}
}
}
else
{
lean_object* v___x_3194_; lean_object* v_buckets_x27_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3199_; 
lean_inc(v_bkt_3175_);
v___x_3194_ = lean_box(0);
v_buckets_x27_3195_ = lean_array_uset(v_buckets_3158_, v___x_3174_, v___x_3194_);
v___x_3196_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3155_, v_b_3156_, v_bkt_3175_);
v___x_3197_ = lean_array_uset(v_buckets_x27_3195_, v___x_3174_, v___x_3196_);
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 1, v___x_3197_);
v___x_3199_ = v___x_3160_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_size_3157_);
lean_ctor_set(v_reuseFailAlloc_3200_, 1, v___x_3197_);
v___x_3199_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
return v___x_3199_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(lean_object* v_atom_3208_, lean_object* v_and_3209_, lean_object* v_or_3210_, lean_object* v_skip_x3f_3211_, lean_object* v_skipConjunct_x3f_3212_, lean_object* v_finishOr_x3f_3213_, lean_object* v_e_3214_, lean_object* v_a_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v_a_3229_; lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = lean_st_ref_get(v_a_3215_);
v___x_3235_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3234_, v_e_3214_);
lean_dec(v___x_3234_);
if (!lean_is_scalar(v___x_3235_))
{
lean_object* v_val_3277_; lean_object* v___x_3279_; uint8_t v_isShared_3280_; uint8_t v_isSharedCheck_3284_; 
lean_dec_ref(v_e_3214_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_dec_ref(v_atom_3208_);
v_val_3277_ = lean_ctor_get(v___x_3235_, 0);
v_isSharedCheck_3284_ = !lean_is_exclusive(v___x_3235_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3279_ = v___x_3235_;
v_isShared_3280_ = v_isSharedCheck_3284_;
goto v_resetjp_3278_;
}
else
{
lean_inc(v_val_3277_);
lean_dec(v___x_3235_);
v___x_3279_ = lean_box(0);
v_isShared_3280_ = v_isSharedCheck_3284_;
goto v_resetjp_3278_;
}
v_resetjp_3278_:
{
lean_object* v___x_3282_; 
if (v_isShared_3280_ == 0)
{
lean_ctor_set_tag(v___x_3279_, 0);
v___x_3282_ = v___x_3279_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v_val_3277_);
v___x_3282_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
return v___x_3282_;
}
}
}
else
{
lean_object* v___x_3236_; 
lean_inc_ref(v_skip_x3f_3211_);
lean_inc_ref(v_e_3214_);
v___x_3236_ = lean_apply_1(v_skip_x3f_3211_, v_e_3214_);
if (lean_obj_tag(v___x_3236_) == 1)
{
lean_object* v_val_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3247_; 
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_dec_ref(v_atom_3208_);
v_val_3237_ = lean_ctor_get(v___x_3236_, 0);
v_isSharedCheck_3247_ = !lean_is_exclusive(v___x_3236_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3239_ = v___x_3236_;
v_isShared_3240_ = v_isSharedCheck_3247_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_val_3237_);
lean_dec(v___x_3236_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3247_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3245_; 
v___x_3241_ = lean_st_ref_take(v_a_3215_);
lean_inc(v_val_3237_);
v___x_3242_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3241_, v_e_3214_, v_val_3237_);
v___x_3243_ = lean_st_ref_put(v_a_3215_, v___x_3242_);
if (v_isShared_3240_ == 0)
{
lean_ctor_set_tag(v___x_3239_, 0);
v___x_3245_ = v___x_3239_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v_val_3237_);
v___x_3245_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
return v___x_3245_;
}
}
}
else
{
lean_object* v___x_3248_; uint8_t v___x_3249_; 
lean_dec(v___x_3236_);
v___x_3248_ = l_Lean_Expr_cleanupAnnotations(v_e_3214_);
v___x_3249_ = l_Lean_Expr_isApp(v___x_3248_);
if (v___x_3249_ == 0)
{
lean_object* v___x_3250_; 
lean_dec_ref(v___x_3248_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_inc(v___y_3226_);
lean_inc_ref(v___y_3225_);
lean_inc(v___y_3224_);
lean_inc_ref(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v___y_3221_);
lean_inc(v___y_3220_);
lean_inc_ref(v___y_3219_);
lean_inc(v___y_3218_);
lean_inc(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc_ref(v_e_3214_);
v___x_3250_ = lean_apply_13(v_atom_3208_, v_e_3214_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, lean_box(0));
if (lean_ptr_tag(v___x_3250_) == 0)
{
lean_object* v_a_3251_; 
v_a_3251_ = lean_ctor_get(v___x_3250_, 0);
lean_inc(v_a_3251_);
lean_dec_ref_known(v___x_3250_, 1);
v_a_3229_ = v_a_3251_;
goto v___jp_3228_;
}
else
{
lean_dec_ref(v_e_3214_);
return v___x_3250_;
}
}
else
{
lean_object* v___x_3252_; uint8_t v___x_3253_; 
v___x_3252_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3248_);
v___x_3253_ = l_Lean_Expr_isApp(v___x_3252_);
if (v___x_3253_ == 0)
{
lean_object* v___x_3254_; 
lean_dec_ref(v___x_3252_);
lean_dec_ref(v___x_3248_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_inc(v___y_3226_);
lean_inc_ref(v___y_3225_);
lean_inc(v___y_3224_);
lean_inc_ref(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v___y_3221_);
lean_inc(v___y_3220_);
lean_inc_ref(v___y_3219_);
lean_inc(v___y_3218_);
lean_inc(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc_ref(v_e_3214_);
v___x_3254_ = lean_apply_13(v_atom_3208_, v_e_3214_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, lean_box(0));
if (lean_ptr_tag(v___x_3254_) == 0)
{
lean_object* v_a_3255_; 
v_a_3255_ = lean_ctor_get(v___x_3254_, 0);
lean_inc(v_a_3255_);
lean_dec_ref_known(v___x_3254_, 1);
v_a_3229_ = v_a_3255_;
goto v___jp_3228_;
}
else
{
lean_dec_ref(v_e_3214_);
return v___x_3254_;
}
}
else
{
lean_object* v_arg_3256_; lean_object* v_arg_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; uint8_t v___x_3260_; 
v_arg_3256_ = lean_ctor_get(v___x_3248_, 1);
lean_inc_ref(v_arg_3256_);
lean_dec_ref(v___x_3248_);
v_arg_3257_ = lean_ctor_get(v___x_3252_, 1);
lean_inc_ref(v_arg_3257_);
v___x_3258_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3252_);
lean_dec_ref(v___x_3252_);
v___x_3259_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3260_ = l_Lean_Expr_isConstOf(v___x_3258_, v___x_3259_);
if (v___x_3260_ == 0)
{
lean_object* v___x_3261_; uint8_t v___x_3262_; 
v___x_3261_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3262_ = l_Lean_Expr_isConstOf(v___x_3258_, v___x_3261_);
lean_dec_ref(v___x_3258_);
if (v___x_3262_ == 0)
{
lean_object* v___x_3263_; 
lean_dec_ref(v_arg_3257_);
lean_dec_ref(v_arg_3256_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_inc(v___y_3226_);
lean_inc_ref(v___y_3225_);
lean_inc(v___y_3224_);
lean_inc_ref(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v___y_3221_);
lean_inc(v___y_3220_);
lean_inc_ref(v___y_3219_);
lean_inc(v___y_3218_);
lean_inc(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc_ref(v_e_3214_);
v___x_3263_ = lean_apply_13(v_atom_3208_, v_e_3214_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, lean_box(0));
if (lean_ptr_tag(v___x_3263_) == 0)
{
lean_object* v_a_3264_; 
v_a_3264_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_a_3264_);
lean_dec_ref_known(v___x_3263_, 1);
v_a_3229_ = v_a_3264_;
goto v___jp_3228_;
}
else
{
lean_dec_ref(v_e_3214_);
return v___x_3263_;
}
}
else
{
lean_object* v___x_3265_; 
lean_inc_ref(v_finishOr_x3f_3213_);
lean_inc_ref(v_skip_x3f_3211_);
lean_inc(v_or_3210_);
lean_inc(v_and_3209_);
lean_inc_ref(v_atom_3208_);
lean_inc_ref(v_skipConjunct_x3f_3212_);
v___x_3265_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3212_, v_atom_3208_, v_and_3209_, v_or_3210_, v_skip_x3f_3211_, v_finishOr_x3f_3213_, v_arg_3257_, v_a_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
if (lean_ptr_tag(v___x_3265_) == 0)
{
lean_object* v_a_3266_; lean_object* v___x_3267_; 
v_a_3266_ = lean_ctor_get(v___x_3265_, 0);
lean_inc(v_a_3266_);
lean_dec_ref_known(v___x_3265_, 1);
lean_inc(v_and_3209_);
v___x_3267_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3212_, v_atom_3208_, v_and_3209_, v_or_3210_, v_skip_x3f_3211_, v_finishOr_x3f_3213_, v_arg_3256_, v_a_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
if (lean_ptr_tag(v___x_3267_) == 0)
{
lean_object* v_a_3268_; lean_object* v___x_3269_; 
v_a_3268_ = lean_ctor_get(v___x_3267_, 0);
lean_inc(v_a_3268_);
lean_dec_ref_known(v___x_3267_, 1);
v___x_3269_ = lean_apply_2(v_and_3209_, v_a_3266_, v_a_3268_);
v_a_3229_ = v___x_3269_;
goto v___jp_3228_;
}
else
{
lean_dec(v_a_3266_);
lean_dec_ref(v_e_3214_);
lean_dec(v_and_3209_);
return v___x_3267_;
}
}
else
{
lean_dec_ref(v_arg_3256_);
lean_dec_ref(v_e_3214_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_dec_ref(v_atom_3208_);
return v___x_3265_;
}
}
}
else
{
lean_object* v___x_3270_; 
lean_dec_ref(v___x_3258_);
lean_inc_ref(v_finishOr_x3f_3213_);
lean_inc_ref(v_skipConjunct_x3f_3212_);
lean_inc_ref(v_skip_x3f_3211_);
lean_inc(v_or_3210_);
lean_inc(v_and_3209_);
lean_inc_ref(v_atom_3208_);
v___x_3270_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3208_, v_and_3209_, v_or_3210_, v_skip_x3f_3211_, v_skipConjunct_x3f_3212_, v_finishOr_x3f_3213_, v_arg_3257_, v_a_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
if (lean_ptr_tag(v___x_3270_) == 0)
{
lean_object* v_a_3271_; lean_object* v___x_3272_; 
v_a_3271_ = lean_ctor_get(v___x_3270_, 0);
lean_inc_n(v_a_3271_, 2);
lean_dec_ref_known(v___x_3270_, 1);
lean_inc_ref(v_finishOr_x3f_3213_);
v___x_3272_ = lean_apply_1(v_finishOr_x3f_3213_, v_a_3271_);
if (lean_obj_tag(v___x_3272_) == 1)
{
lean_object* v_val_3273_; 
lean_dec(v_a_3271_);
lean_dec_ref(v_arg_3256_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_dec_ref(v_atom_3208_);
v_val_3273_ = lean_ctor_get(v___x_3272_, 0);
lean_inc(v_val_3273_);
lean_dec_ref_known(v___x_3272_, 1);
v_a_3229_ = v_val_3273_;
goto v___jp_3228_;
}
else
{
lean_object* v___x_3274_; 
lean_dec(v___x_3272_);
lean_inc(v_or_3210_);
v___x_3274_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3208_, v_and_3209_, v_or_3210_, v_skip_x3f_3211_, v_skipConjunct_x3f_3212_, v_finishOr_x3f_3213_, v_arg_3256_, v_a_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
if (lean_ptr_tag(v___x_3274_) == 0)
{
lean_object* v_a_3275_; lean_object* v___x_3276_; 
v_a_3275_ = lean_ctor_get(v___x_3274_, 0);
lean_inc(v_a_3275_);
lean_dec_ref_known(v___x_3274_, 1);
v___x_3276_ = lean_apply_2(v_or_3210_, v_a_3271_, v_a_3275_);
v_a_3229_ = v___x_3276_;
goto v___jp_3228_;
}
else
{
lean_dec(v_a_3271_);
lean_dec_ref(v_e_3214_);
lean_dec(v_or_3210_);
return v___x_3274_;
}
}
}
else
{
lean_dec_ref(v_arg_3256_);
lean_dec_ref(v_e_3214_);
lean_dec_ref(v_finishOr_x3f_3213_);
lean_dec_ref(v_skipConjunct_x3f_3212_);
lean_dec_ref(v_skip_x3f_3211_);
lean_dec(v_or_3210_);
lean_dec(v_and_3209_);
lean_dec_ref(v_atom_3208_);
return v___x_3270_;
}
}
}
}
}
}
v___jp_3228_:
{
lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3230_ = lean_st_ref_take(v_a_3215_);
lean_inc(v_a_3229_);
v___x_3231_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3230_, v_e_3214_, v_a_3229_);
v___x_3232_ = lean_st_ref_put(v_a_3215_, v___x_3231_);
v___x_3233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3233_, 0, v_a_3229_);
return v___x_3233_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(lean_object* v_skipConjunct_x3f_3285_, lean_object* v_atom_3286_, lean_object* v_and_3287_, lean_object* v_or_3288_, lean_object* v_skip_x3f_3289_, lean_object* v_finishOr_x3f_3290_, lean_object* v_e_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_){
_start:
{
lean_object* v___x_3305_; 
lean_inc_ref(v_skipConjunct_x3f_3285_);
lean_inc_ref(v_e_3291_);
v___x_3305_ = lean_apply_1(v_skipConjunct_x3f_3285_, v_e_3291_);
if (lean_obj_tag(v___x_3305_) == 1)
{
lean_object* v_val_3306_; lean_object* v___x_3308_; uint8_t v_isShared_3309_; uint8_t v_isSharedCheck_3313_; 
lean_dec_ref(v_e_3291_);
lean_dec_ref(v_finishOr_x3f_3290_);
lean_dec_ref(v_skip_x3f_3289_);
lean_dec(v_or_3288_);
lean_dec(v_and_3287_);
lean_dec_ref(v_atom_3286_);
lean_dec_ref(v_skipConjunct_x3f_3285_);
v_val_3306_ = lean_ctor_get(v___x_3305_, 0);
v_isSharedCheck_3313_ = !lean_is_exclusive(v___x_3305_);
if (v_isSharedCheck_3313_ == 0)
{
v___x_3308_ = v___x_3305_;
v_isShared_3309_ = v_isSharedCheck_3313_;
goto v_resetjp_3307_;
}
else
{
lean_inc(v_val_3306_);
lean_dec(v___x_3305_);
v___x_3308_ = lean_box(0);
v_isShared_3309_ = v_isSharedCheck_3313_;
goto v_resetjp_3307_;
}
v_resetjp_3307_:
{
lean_object* v___x_3311_; 
if (v_isShared_3309_ == 0)
{
lean_ctor_set_tag(v___x_3308_, 0);
v___x_3311_ = v___x_3308_;
goto v_reusejp_3310_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v_val_3306_);
v___x_3311_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3310_;
}
v_reusejp_3310_:
{
return v___x_3311_;
}
}
}
else
{
lean_object* v___x_3314_; 
lean_dec(v___x_3305_);
v___x_3314_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3286_, v_and_3287_, v_or_3288_, v_skip_x3f_3289_, v_skipConjunct_x3f_3285_, v_finishOr_x3f_3290_, v_e_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_);
return v___x_3314_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_3315_ = _args[0];
lean_object* v_atom_3316_ = _args[1];
lean_object* v_and_3317_ = _args[2];
lean_object* v_or_3318_ = _args[3];
lean_object* v_skip_x3f_3319_ = _args[4];
lean_object* v_finishOr_x3f_3320_ = _args[5];
lean_object* v_e_3321_ = _args[6];
lean_object* v___y_3322_ = _args[7];
lean_object* v___y_3323_ = _args[8];
lean_object* v___y_3324_ = _args[9];
lean_object* v___y_3325_ = _args[10];
lean_object* v___y_3326_ = _args[11];
lean_object* v___y_3327_ = _args[12];
lean_object* v___y_3328_ = _args[13];
lean_object* v___y_3329_ = _args[14];
lean_object* v___y_3330_ = _args[15];
lean_object* v___y_3331_ = _args[16];
lean_object* v___y_3332_ = _args[17];
lean_object* v___y_3333_ = _args[18];
lean_object* v___y_3334_ = _args[19];
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3315_, v_atom_3316_, v_and_3317_, v_or_3318_, v_skip_x3f_3319_, v_finishOr_x3f_3320_, v_e_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec(v___y_3324_);
lean_dec(v___y_3323_);
lean_dec(v___y_3322_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3336_ = _args[0];
lean_object* v_and_3337_ = _args[1];
lean_object* v_or_3338_ = _args[2];
lean_object* v_skip_x3f_3339_ = _args[3];
lean_object* v_skipConjunct_x3f_3340_ = _args[4];
lean_object* v_finishOr_x3f_3341_ = _args[5];
lean_object* v_e_3342_ = _args[6];
lean_object* v_a_3343_ = _args[7];
lean_object* v___y_3344_ = _args[8];
lean_object* v___y_3345_ = _args[9];
lean_object* v___y_3346_ = _args[10];
lean_object* v___y_3347_ = _args[11];
lean_object* v___y_3348_ = _args[12];
lean_object* v___y_3349_ = _args[13];
lean_object* v___y_3350_ = _args[14];
lean_object* v___y_3351_ = _args[15];
lean_object* v___y_3352_ = _args[16];
lean_object* v___y_3353_ = _args[17];
lean_object* v___y_3354_ = _args[18];
lean_object* v___y_3355_ = _args[19];
_start:
{
lean_object* v_res_3356_; 
v_res_3356_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3336_, v_and_3337_, v_or_3338_, v_skip_x3f_3339_, v_skipConjunct_x3f_3340_, v_finishOr_x3f_3341_, v_e_3342_, v_a_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3347_);
lean_dec(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec(v___y_3344_);
lean_dec(v_a_3343_);
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(lean_object* v_x_3357_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = lean_box(0);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed(lean_object* v_x_3359_){
_start:
{
lean_object* v_res_3360_; 
v_res_3360_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(v_x_3359_);
lean_dec(v_x_3359_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(lean_object* v_atom_3363_, lean_object* v_and_3364_, lean_object* v_or_3365_, lean_object* v_e_3366_, lean_object* v_known_x3f_3367_, lean_object* v_a_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_){
_start:
{
lean_object* v___f_3381_; lean_object* v___f_3382_; lean_object* v___x_3383_; 
v___f_3381_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0));
v___f_3382_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1));
v___x_3383_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3363_, v_and_3364_, v_or_3365_, v_known_x3f_3367_, v___f_3381_, v___f_3382_, v_e_3366_, v_a_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3384_ = _args[0];
lean_object* v_and_3385_ = _args[1];
lean_object* v_or_3386_ = _args[2];
lean_object* v_e_3387_ = _args[3];
lean_object* v_known_x3f_3388_ = _args[4];
lean_object* v_a_3389_ = _args[5];
lean_object* v___y_3390_ = _args[6];
lean_object* v___y_3391_ = _args[7];
lean_object* v___y_3392_ = _args[8];
lean_object* v___y_3393_ = _args[9];
lean_object* v___y_3394_ = _args[10];
lean_object* v___y_3395_ = _args[11];
lean_object* v___y_3396_ = _args[12];
lean_object* v___y_3397_ = _args[13];
lean_object* v___y_3398_ = _args[14];
lean_object* v___y_3399_ = _args[15];
lean_object* v___y_3400_ = _args[16];
lean_object* v___y_3401_ = _args[17];
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3384_, v_and_3385_, v_or_3386_, v_e_3387_, v_known_x3f_3388_, v_a_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_);
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec(v___y_3391_);
lean_dec(v___y_3390_);
lean_dec(v_a_3389_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(lean_object* v_e_3409_, lean_object* v_supported_3410_, lean_object* v_a_3411_, lean_object* v_a_3412_, lean_object* v_a_3413_, lean_object* v_a_3414_, lean_object* v_a_3415_, lean_object* v_a_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_, lean_object* v_a_3422_){
_start:
{
lean_object* v___x_3428_; uint8_t v___x_3429_; 
v___x_3428_ = l_Lean_Expr_cleanupAnnotations(v_e_3409_);
v___x_3429_ = l_Lean_Expr_isApp(v___x_3428_);
if (v___x_3429_ == 0)
{
lean_dec_ref(v___x_3428_);
lean_dec_ref(v_supported_3410_);
lean_dec_ref(v_e_3409_);
goto v___jp_3424_;
}
else
{
lean_object* v___x_3430_; uint8_t v___x_3431_; 
v___x_3430_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3428_);
lean_dec_ref(v___x_3428_);
v___x_3431_ = l_Lean_Expr_isApp(v___x_3430_);
if (v___x_3431_ == 0)
{
lean_dec_ref(v___x_3430_);
lean_dec_ref(v_supported_3410_);
lean_dec_ref(v_e_3409_);
goto v___jp_3424_;
}
else
{
lean_object* v___x_3432_; lean_object* v___x_3433_; uint8_t v___x_3434_; 
v___x_3432_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3430_);
lean_dec_ref(v___x_3430_);
v___x_3433_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3434_ = l_Lean_Expr_isConstOf(v___x_3432_, v___x_3433_);
lean_dec_ref(v___x_3432_);
if (v___x_3434_ == 0)
{
lean_dec_ref(v_supported_3410_);
lean_dec_ref(v_e_3409_);
goto v___jp_3424_;
}
else
{
lean_object* v___f_3435_; lean_object* v___f_3436_; lean_object* v___f_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___f_3435_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1));
v___f_3436_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2));
v___f_3437_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2), 2, 1);
lean_closure_set(v___f_3437_, 0, v_supported_3410_);
v___x_3438_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3));
v___x_3439_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v___x_3438_, v___f_3435_, v___f_3436_, v_e_3409_, v___f_3437_, v_a_3411_, v_a_3412_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_);
if (lean_ptr_tag(v___x_3439_) == 0)
{
lean_object* v_a_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3453_; 
v_a_3440_ = lean_ctor_get(v___x_3439_, 0);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___x_3439_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3442_ = v___x_3439_;
v_isShared_3443_ = v_isSharedCheck_3453_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_a_3440_);
lean_dec(v___x_3439_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3453_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
if (!lean_is_scalar(v_a_3440_))
{
lean_object* v___x_3444_; lean_object* v___x_3446_; 
lean_dec_ref_known(v_a_3440_, 5);
v___x_3444_ = lean_box(v___x_3434_);
if (v_isShared_3443_ == 0)
{
lean_ctor_set(v___x_3442_, 0, v___x_3444_);
v___x_3446_ = v___x_3442_;
goto v_reusejp_3445_;
}
else
{
lean_object* v_reuseFailAlloc_3447_; 
v_reuseFailAlloc_3447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3447_, 0, v___x_3444_);
v___x_3446_ = v_reuseFailAlloc_3447_;
goto v_reusejp_3445_;
}
v_reusejp_3445_:
{
return v___x_3446_;
}
}
else
{
uint8_t v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3451_; 
v___x_3448_ = 0;
v___x_3449_ = lean_box(v___x_3448_);
if (v_isShared_3443_ == 0)
{
lean_ctor_set(v___x_3442_, 0, v___x_3449_);
v___x_3451_ = v___x_3442_;
goto v_reusejp_3450_;
}
else
{
lean_object* v_reuseFailAlloc_3452_; 
v_reuseFailAlloc_3452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3452_, 0, v___x_3449_);
v___x_3451_ = v_reuseFailAlloc_3452_;
goto v_reusejp_3450_;
}
v_reusejp_3450_:
{
return v___x_3451_;
}
}
}
}
else
{
lean_object* v_a_3454_; lean_object* v___x_3456_; uint8_t v_isShared_3457_; uint8_t v_isSharedCheck_3461_; 
v_a_3454_ = lean_ctor_get(v___x_3439_, 0);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3439_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3456_ = v___x_3439_;
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
else
{
lean_inc(v_a_3454_);
lean_dec(v___x_3439_);
v___x_3456_ = lean_box(0);
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
v_resetjp_3455_:
{
lean_object* v___x_3459_; 
if (v_isShared_3457_ == 0)
{
v___x_3459_ = v___x_3456_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_a_3454_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
return v___x_3459_;
}
}
}
}
}
}
v___jp_3424_:
{
uint8_t v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v___x_3425_ = 1;
v___x_3426_ = lean_box(v___x_3425_);
v___x_3427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3426_);
return v___x_3427_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed(lean_object* v_e_3462_, lean_object* v_supported_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_){
_start:
{
lean_object* v_res_3477_; 
v_res_3477_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(v_e_3462_, v_supported_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_, v_a_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_);
lean_dec(v_a_3475_);
lean_dec_ref(v_a_3474_);
lean_dec(v_a_3473_);
lean_dec_ref(v_a_3472_);
lean_dec(v_a_3471_);
lean_dec_ref(v_a_3470_);
lean_dec(v_a_3469_);
lean_dec_ref(v_a_3468_);
lean_dec(v_a_3467_);
lean_dec(v_a_3466_);
lean_dec(v_a_3465_);
lean_dec(v_a_3464_);
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(lean_object* v_00_u03c3_3478_, lean_object* v_inst_3479_, lean_object* v_atom_3480_, lean_object* v_and_3481_, lean_object* v_or_3482_, lean_object* v_e_3483_, lean_object* v_known_x3f_3484_, lean_object* v_a_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_){
_start:
{
lean_object* v___x_3498_; 
v___x_3498_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3480_, v_and_3481_, v_or_3482_, v_e_3483_, v_known_x3f_3484_, v_a_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_);
return v___x_3498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3499_ = _args[0];
lean_object* v_inst_3500_ = _args[1];
lean_object* v_atom_3501_ = _args[2];
lean_object* v_and_3502_ = _args[3];
lean_object* v_or_3503_ = _args[4];
lean_object* v_e_3504_ = _args[5];
lean_object* v_known_x3f_3505_ = _args[6];
lean_object* v_a_3506_ = _args[7];
lean_object* v___y_3507_ = _args[8];
lean_object* v___y_3508_ = _args[9];
lean_object* v___y_3509_ = _args[10];
lean_object* v___y_3510_ = _args[11];
lean_object* v___y_3511_ = _args[12];
lean_object* v___y_3512_ = _args[13];
lean_object* v___y_3513_ = _args[14];
lean_object* v___y_3514_ = _args[15];
lean_object* v___y_3515_ = _args[16];
lean_object* v___y_3516_ = _args[17];
lean_object* v___y_3517_ = _args[18];
lean_object* v___y_3518_ = _args[19];
_start:
{
lean_object* v_res_3519_; 
v_res_3519_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(v_00_u03c3_3499_, v_inst_3500_, v_atom_3501_, v_and_3502_, v_or_3503_, v_e_3504_, v_known_x3f_3505_, v_a_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_);
lean_dec(v___y_3517_);
lean_dec_ref(v___y_3516_);
lean_dec(v___y_3515_);
lean_dec_ref(v___y_3514_);
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec(v___y_3509_);
lean_dec(v___y_3508_);
lean_dec(v___y_3507_);
lean_dec(v_a_3506_);
return v_res_3519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(lean_object* v_00_u03c3_3520_, lean_object* v_inst_3521_, lean_object* v_atom_3522_, lean_object* v_and_3523_, lean_object* v_or_3524_, lean_object* v_skip_x3f_3525_, lean_object* v_skipConjunct_x3f_3526_, lean_object* v_finishOr_x3f_3527_, lean_object* v_e_3528_, lean_object* v_a_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_){
_start:
{
lean_object* v___x_3542_; 
v___x_3542_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3522_, v_and_3523_, v_or_3524_, v_skip_x3f_3525_, v_skipConjunct_x3f_3526_, v_finishOr_x3f_3527_, v_e_3528_, v_a_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_);
return v___x_3542_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3543_ = _args[0];
lean_object* v_inst_3544_ = _args[1];
lean_object* v_atom_3545_ = _args[2];
lean_object* v_and_3546_ = _args[3];
lean_object* v_or_3547_ = _args[4];
lean_object* v_skip_x3f_3548_ = _args[5];
lean_object* v_skipConjunct_x3f_3549_ = _args[6];
lean_object* v_finishOr_x3f_3550_ = _args[7];
lean_object* v_e_3551_ = _args[8];
lean_object* v_a_3552_ = _args[9];
lean_object* v___y_3553_ = _args[10];
lean_object* v___y_3554_ = _args[11];
lean_object* v___y_3555_ = _args[12];
lean_object* v___y_3556_ = _args[13];
lean_object* v___y_3557_ = _args[14];
lean_object* v___y_3558_ = _args[15];
lean_object* v___y_3559_ = _args[16];
lean_object* v___y_3560_ = _args[17];
lean_object* v___y_3561_ = _args[18];
lean_object* v___y_3562_ = _args[19];
lean_object* v___y_3563_ = _args[20];
lean_object* v___y_3564_ = _args[21];
_start:
{
lean_object* v_res_3565_; 
v_res_3565_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(v_00_u03c3_3543_, v_inst_3544_, v_atom_3545_, v_and_3546_, v_or_3547_, v_skip_x3f_3548_, v_skipConjunct_x3f_3549_, v_finishOr_x3f_3550_, v_e_3551_, v_a_3552_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
lean_dec(v___y_3563_);
lean_dec_ref(v___y_3562_);
lean_dec(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3557_);
lean_dec_ref(v___y_3556_);
lean_dec(v___y_3555_);
lean_dec(v___y_3554_);
lean_dec(v___y_3553_);
lean_dec(v_a_3552_);
return v_res_3565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3566_, lean_object* v_m_3567_, lean_object* v_a_3568_, lean_object* v_b_3569_){
_start:
{
lean_object* v___x_3570_; 
v___x_3570_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v_m_3567_, v_a_3568_, v_b_3569_);
return v___x_3570_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3571_, lean_object* v_m_3572_, lean_object* v_a_3573_){
_start:
{
lean_object* v___x_3574_; 
v___x_3574_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3572_, v_a_3573_);
return v___x_3574_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3575_, lean_object* v_m_3576_, lean_object* v_a_3577_){
_start:
{
lean_object* v_res_3578_; 
v_res_3578_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(v_00_u03b2_3575_, v_m_3576_, v_a_3577_);
lean_dec_ref(v_a_3577_);
lean_dec_ref(v_m_3576_);
return v_res_3578_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3579_, lean_object* v_a_3580_, lean_object* v_x_3581_){
_start:
{
uint8_t v___x_3582_; 
v___x_3582_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3580_, v_x_3581_);
return v___x_3582_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3583_, lean_object* v_a_3584_, lean_object* v_x_3585_){
_start:
{
uint8_t v_res_3586_; lean_object* v_r_3587_; 
v_res_3586_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_3583_, v_a_3584_, v_x_3585_);
lean_dec(v_x_3585_);
lean_dec_ref(v_a_3584_);
v_r_3587_ = lean_box(v_res_3586_);
return v_r_3587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3588_, lean_object* v_data_3589_){
_start:
{
lean_object* v___x_3590_; 
v___x_3590_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_data_3589_);
return v___x_3590_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3591_, lean_object* v_a_3592_, lean_object* v_b_3593_, lean_object* v_x_3594_){
_start:
{
lean_object* v___x_3595_; 
v___x_3595_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3592_, v_b_3593_, v_x_3594_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_3596_, lean_object* v_a_3597_, lean_object* v_x_3598_){
_start:
{
lean_object* v___x_3599_; 
v___x_3599_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3597_, v_x_3598_);
return v___x_3599_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_00_u03b2_3600_, lean_object* v_a_3601_, lean_object* v_x_3602_){
_start:
{
lean_object* v_res_3603_; 
v_res_3603_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(v_00_u03b2_3600_, v_a_3601_, v_x_3602_);
lean_dec(v_x_3602_);
lean_dec_ref(v_a_3601_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_3604_, lean_object* v_i_3605_, lean_object* v_source_3606_, lean_object* v_target_3607_){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_i_3605_, v_source_3606_, v_target_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_3609_, lean_object* v_x_3610_, lean_object* v_x_3611_){
_start:
{
lean_object* v___x_3612_; 
v___x_3612_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_x_3610_, v_x_3611_);
return v___x_3612_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(uint8_t v_a_3613_, uint8_t v_lia_3614_, lean_object* v_x_3615_){
_start:
{
lean_object* v_ordered_3616_; 
v_ordered_3616_ = lean_ctor_get(v_x_3615_, 0);
if (!lean_is_scalar(v_ordered_3616_))
{
return v_a_3613_;
}
else
{
return v_lia_3614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed(lean_object* v_a_3617_, lean_object* v_lia_3618_, lean_object* v_x_3619_){
_start:
{
uint8_t v_a_71049__boxed_3620_; uint8_t v_lia_boxed_3621_; uint8_t v_res_3622_; lean_object* v_r_3623_; 
v_a_71049__boxed_3620_ = lean_unbox(v_a_3617_);
v_lia_boxed_3621_ = lean_unbox(v_lia_3618_);
v_res_3622_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(v_a_71049__boxed_3620_, v_lia_boxed_3621_, v_x_3619_);
lean_dec_ref(v_x_3619_);
v_r_3623_ = lean_box(v_res_3622_);
return v_r_3623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(lean_object* v_a_3624_, lean_object* v_e_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_){
_start:
{
lean_object* v___x_3639_; 
v___x_3639_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_a_3624_, v_e_3625_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_, v___y_3636_, v___y_3637_);
return v___x_3639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed(lean_object* v_a_3640_, lean_object* v_e_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_){
_start:
{
lean_object* v_res_3655_; 
v_res_3655_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(v_a_3640_, v_e_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec_ref(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec(v___y_3645_);
lean_dec(v___y_3644_);
lean_dec(v___y_3643_);
lean_dec(v___y_3642_);
return v_res_3655_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(lean_object* v_msg_3656_){
_start:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; 
v___x_3657_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_instInhabitedAdmission;
v___x_3658_ = lean_panic_fn_borrowed(v___x_3657_, v_msg_3656_);
return v___x_3658_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3662_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2));
v___x_3663_ = lean_unsigned_to_nat(11u);
v___x_3664_ = lean_unsigned_to_nat(163u);
v___x_3665_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1));
v___x_3666_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0));
v___x_3667_ = l_mkPanicMessageWithDecl(v___x_3666_, v___x_3665_, v___x_3664_, v___x_3663_, v___x_3662_);
return v___x_3667_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(lean_object* v_a_3668_, lean_object* v_x_3669_){
_start:
{
if (!lean_is_scalar(v_x_3669_))
{
lean_object* v_key_3672_; lean_object* v_value_3673_; lean_object* v_tail_3674_; uint8_t v___x_3675_; 
v_key_3672_ = lean_ctor_get(v_x_3669_, 0);
v_value_3673_ = lean_ctor_get(v_x_3669_, 1);
v_tail_3674_ = lean_ctor_get(v_x_3669_, 2);
v___x_3675_ = l_Lean_ExprStructEq_beq(v_key_3672_, v_a_3668_);
if (v___x_3675_ == 0)
{
v_x_3669_ = v_tail_3674_;
goto _start;
}
else
{
lean_inc(v_value_3673_);
return v_value_3673_;
}
}
else
{
lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3670_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3);
v___x_3671_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(v___x_3670_);
return v___x_3671_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___boxed(lean_object* v_a_3677_, lean_object* v_x_3678_){
_start:
{
lean_object* v_res_3679_; 
v_res_3679_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3677_, v_x_3678_);
lean_dec(v_x_3678_);
lean_dec_ref(v_a_3677_);
return v_res_3679_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(lean_object* v_m_3680_, lean_object* v_a_3681_){
_start:
{
lean_object* v_buckets_3682_; lean_object* v___x_3683_; uint64_t v___x_3684_; uint64_t v___x_3685_; uint64_t v___x_3686_; uint64_t v_fold_3687_; uint64_t v___x_3688_; uint64_t v___x_3689_; uint64_t v___x_3690_; size_t v___x_3691_; size_t v___x_3692_; size_t v___x_3693_; size_t v___x_3694_; size_t v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; 
v_buckets_3682_ = lean_ctor_get(v_m_3680_, 1);
v___x_3683_ = lean_array_get_size(v_buckets_3682_);
v___x_3684_ = l_Lean_ExprStructEq_hash(v_a_3681_);
v___x_3685_ = 32ULL;
v___x_3686_ = lean_uint64_shift_right(v___x_3684_, v___x_3685_);
v_fold_3687_ = lean_uint64_xor(v___x_3684_, v___x_3686_);
v___x_3688_ = 16ULL;
v___x_3689_ = lean_uint64_shift_right(v_fold_3687_, v___x_3688_);
v___x_3690_ = lean_uint64_xor(v_fold_3687_, v___x_3689_);
v___x_3691_ = lean_uint64_to_usize(v___x_3690_);
v___x_3692_ = lean_usize_of_nat(v___x_3683_);
v___x_3693_ = ((size_t)1ULL);
v___x_3694_ = lean_usize_sub(v___x_3692_, v___x_3693_);
v___x_3695_ = lean_usize_land(v___x_3691_, v___x_3694_);
v___x_3696_ = lean_array_uget_borrowed(v_buckets_3682_, v___x_3695_);
v___x_3697_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3681_, v___x_3696_);
return v___x_3697_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1___boxed(lean_object* v_m_3698_, lean_object* v_a_3699_){
_start:
{
lean_object* v_res_3700_; 
v_res_3700_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_m_3698_, v_a_3699_);
lean_dec_ref(v_a_3699_);
lean_dec_ref(v_m_3698_);
return v_res_3700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(lean_object* v_val_3701_, lean_object* v_empty_3702_, lean_object* v_c_3703_){
_start:
{
lean_object* v___x_3704_; uint8_t v_conjunct_3705_; uint8_t v___x_3706_; uint8_t v___x_3707_; 
v___x_3704_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3701_, v_c_3703_);
v_conjunct_3705_ = lean_ctor_get_uint8(v___x_3704_, 1);
lean_dec_ref(v___x_3704_);
v___x_3706_ = 0;
v___x_3707_ = l_Lean_instBEqLBool_beq(v_conjunct_3705_, v___x_3706_);
if (v___x_3707_ == 0)
{
lean_object* v___x_3708_; 
lean_dec(v_empty_3702_);
v___x_3708_ = lean_box(0);
return v___x_3708_;
}
else
{
lean_object* v___x_3709_; 
v___x_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3709_, 0, v_empty_3702_);
return v___x_3709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed(lean_object* v_val_3710_, lean_object* v_empty_3711_, lean_object* v_c_3712_){
_start:
{
lean_object* v_res_3713_; 
v_res_3713_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(v_val_3710_, v_empty_3711_, v_c_3712_);
lean_dec_ref(v_c_3712_);
lean_dec_ref(v_val_3710_);
return v_res_3713_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(lean_object* v_val_3714_, lean_object* v_sub_3715_){
_start:
{
lean_object* v___x_3716_; 
v___x_3716_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_val_3714_, v_sub_3715_);
if (!lean_is_scalar(v___x_3716_))
{
lean_object* v_val_3718_; uint8_t v_supported_3719_; 
v_val_3718_ = lean_ctor_get(v___x_3716_, 0);
lean_inc(v_val_3718_);
lean_dec_ref_known(v___x_3716_, 1);
v_supported_3719_ = lean_ctor_get_uint8(v_val_3718_, 0);
lean_dec(v_val_3718_);
return v_supported_3719_;
}
else
{
uint8_t v___x_3717_; 
v___x_3717_ = 0;
return v___x_3717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed(lean_object* v_val_3720_, lean_object* v_sub_3721_){
_start:
{
uint8_t v_res_3722_; lean_object* v_r_3723_; 
v_res_3722_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(v_val_3720_, v_sub_3721_);
lean_dec_ref(v_sub_3721_);
lean_dec_ref(v_val_3720_);
v_r_3723_ = lean_box(v_res_3722_);
return v_r_3723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(lean_object* v_canContribute_3724_, lean_object* v_admitConjunct_3725_, lean_object* v_e_3726_, lean_object* v_a_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_){
_start:
{
uint8_t v_supported_3742_; lean_object* v___y_3743_; lean_object* v___x_3750_; lean_object* v_fst_3752_; lean_object* v_snd_3753_; lean_object* v___y_3761_; lean_object* v___x_3764_; 
v___x_3750_ = lean_st_ref_get(v_a_3727_);
v___x_3764_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3750_, v_e_3726_);
lean_dec(v___x_3750_);
if (lean_obj_tag(v___x_3764_) == 1)
{
lean_object* v_val_3765_; lean_object* v___x_3767_; uint8_t v_isShared_3768_; uint8_t v_isSharedCheck_3772_; 
lean_dec_ref(v_e_3726_);
lean_dec_ref(v_admitConjunct_3725_);
lean_dec_ref(v_canContribute_3724_);
v_val_3765_ = lean_ctor_get(v___x_3764_, 0);
v_isSharedCheck_3772_ = !lean_is_exclusive(v___x_3764_);
if (v_isSharedCheck_3772_ == 0)
{
v___x_3767_ = v___x_3764_;
v_isShared_3768_ = v_isSharedCheck_3772_;
goto v_resetjp_3766_;
}
else
{
lean_inc(v_val_3765_);
lean_dec(v___x_3764_);
v___x_3767_ = lean_box(0);
v_isShared_3768_ = v_isSharedCheck_3772_;
goto v_resetjp_3766_;
}
v_resetjp_3766_:
{
lean_object* v___x_3770_; 
if (v_isShared_3768_ == 0)
{
lean_ctor_set_tag(v___x_3767_, 0);
v___x_3770_ = v___x_3767_;
goto v_reusejp_3769_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v_val_3765_);
v___x_3770_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3769_;
}
v_reusejp_3769_:
{
return v___x_3770_;
}
}
}
else
{
lean_object* v___x_3773_; uint8_t v___x_3774_; 
lean_dec(v___x_3764_);
v___x_3773_ = l_Lean_Expr_cleanupAnnotations(v_e_3726_);
v___x_3774_ = l_Lean_Expr_isApp(v___x_3773_);
if (v___x_3774_ == 0)
{
lean_dec_ref(v___x_3773_);
lean_dec_ref(v_admitConjunct_3725_);
v___y_3761_ = v_a_3727_;
goto v___jp_3760_;
}
else
{
lean_object* v___x_3775_; uint8_t v___x_3776_; 
v___x_3775_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3773_);
v___x_3776_ = l_Lean_Expr_isApp(v___x_3775_);
if (v___x_3776_ == 0)
{
lean_dec_ref(v___x_3775_);
lean_dec_ref(v___x_3773_);
lean_dec_ref(v_admitConjunct_3725_);
v___y_3761_ = v_a_3727_;
goto v___jp_3760_;
}
else
{
lean_object* v_arg_3777_; lean_object* v_arg_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; uint8_t v___x_3781_; 
v_arg_3777_ = lean_ctor_get(v___x_3773_, 1);
lean_inc_ref(v_arg_3777_);
lean_dec_ref(v___x_3773_);
v_arg_3778_ = lean_ctor_get(v___x_3775_, 1);
lean_inc_ref(v_arg_3778_);
v___x_3779_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3775_);
lean_dec_ref(v___x_3775_);
v___x_3780_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3781_ = l_Lean_Expr_isConstOf(v___x_3779_, v___x_3780_);
if (v___x_3781_ == 0)
{
lean_object* v___x_3782_; uint8_t v___x_3783_; 
v___x_3782_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3783_ = l_Lean_Expr_isConstOf(v___x_3779_, v___x_3782_);
lean_dec_ref(v___x_3779_);
if (v___x_3783_ == 0)
{
lean_dec_ref(v_arg_3778_);
lean_dec_ref(v_arg_3777_);
lean_dec_ref(v_admitConjunct_3725_);
v___y_3761_ = v_a_3727_;
goto v___jp_3760_;
}
else
{
lean_object* v___x_3784_; 
lean_inc_ref(v_admitConjunct_3725_);
lean_inc_ref(v_canContribute_3724_);
v___x_3784_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3724_, v_admitConjunct_3725_, v_arg_3778_, v_a_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
if (lean_ptr_tag(v___x_3784_) == 0)
{
lean_object* v_a_3785_; lean_object* v___x_3786_; 
v_a_3785_ = lean_ctor_get(v___x_3784_, 0);
lean_inc(v_a_3785_);
lean_dec_ref_known(v___x_3784_, 1);
v___x_3786_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3724_, v_admitConjunct_3725_, v_arg_3777_, v_a_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
if (lean_ptr_tag(v___x_3786_) == 0)
{
uint8_t v___x_3787_; 
v___x_3787_ = lean_unbox(v_a_3785_);
if (v___x_3787_ == 0)
{
lean_object* v_a_3788_; uint8_t v___x_3789_; 
lean_dec(v_a_3785_);
v_a_3788_ = lean_ctor_get(v___x_3786_, 0);
lean_inc(v_a_3788_);
lean_dec_ref_known(v___x_3786_, 1);
v___x_3789_ = lean_unbox(v_a_3788_);
lean_dec(v_a_3788_);
v_supported_3742_ = v___x_3789_;
v___y_3743_ = v_a_3727_;
goto v___jp_3741_;
}
else
{
uint8_t v___x_3790_; 
lean_dec_ref_known(v___x_3786_, 1);
v___x_3790_ = lean_unbox(v_a_3785_);
lean_dec(v_a_3785_);
v_supported_3742_ = v___x_3790_;
v___y_3743_ = v_a_3727_;
goto v___jp_3741_;
}
}
else
{
lean_object* v_a_3791_; lean_object* v___x_3793_; uint8_t v_isShared_3794_; uint8_t v_isSharedCheck_3798_; 
lean_dec(v_a_3785_);
lean_dec_ref(v_e_3726_);
v_a_3791_ = lean_ctor_get(v___x_3786_, 0);
v_isSharedCheck_3798_ = !lean_is_exclusive(v___x_3786_);
if (v_isSharedCheck_3798_ == 0)
{
v___x_3793_ = v___x_3786_;
v_isShared_3794_ = v_isSharedCheck_3798_;
goto v_resetjp_3792_;
}
else
{
lean_inc(v_a_3791_);
lean_dec(v___x_3786_);
v___x_3793_ = lean_box(0);
v_isShared_3794_ = v_isSharedCheck_3798_;
goto v_resetjp_3792_;
}
v_resetjp_3792_:
{
lean_object* v___x_3796_; 
if (v_isShared_3794_ == 0)
{
v___x_3796_ = v___x_3793_;
goto v_reusejp_3795_;
}
else
{
lean_object* v_reuseFailAlloc_3797_; 
v_reuseFailAlloc_3797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3797_, 0, v_a_3791_);
v___x_3796_ = v_reuseFailAlloc_3797_;
goto v_reusejp_3795_;
}
v_reusejp_3795_:
{
return v___x_3796_;
}
}
}
}
else
{
lean_object* v_a_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3806_; 
lean_dec_ref(v_arg_3777_);
lean_dec_ref(v_e_3726_);
lean_dec_ref(v_admitConjunct_3725_);
lean_dec_ref(v_canContribute_3724_);
v_a_3799_ = lean_ctor_get(v___x_3784_, 0);
v_isSharedCheck_3806_ = !lean_is_exclusive(v___x_3784_);
if (v_isSharedCheck_3806_ == 0)
{
v___x_3801_ = v___x_3784_;
v_isShared_3802_ = v_isSharedCheck_3806_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_a_3799_);
lean_dec(v___x_3784_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3806_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3804_; 
if (v_isShared_3802_ == 0)
{
v___x_3804_ = v___x_3801_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v_a_3799_);
v___x_3804_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
return v___x_3804_;
}
}
}
}
}
else
{
uint32_t v___x_3807_; uint32_t v___x_3808_; uint8_t v___x_3809_; 
lean_dec_ref(v___x_3779_);
v___x_3807_ = l_Lean_Expr_approxDepth(v_arg_3778_);
v___x_3808_ = l_Lean_Expr_approxDepth(v_arg_3777_);
v___x_3809_ = lean_uint32_dec_le(v___x_3807_, v___x_3808_);
if (v___x_3809_ == 0)
{
v_fst_3752_ = v_arg_3777_;
v_snd_3753_ = v_arg_3778_;
goto v___jp_3751_;
}
else
{
v_fst_3752_ = v_arg_3778_;
v_snd_3753_ = v_arg_3777_;
goto v___jp_3751_;
}
}
}
}
}
v___jp_3741_:
{
uint8_t v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
v___x_3744_ = 2;
v___x_3745_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3745_, 0, v_supported_3742_);
lean_ctor_set_uint8(v___x_3745_, 1, v___x_3744_);
v___x_3746_ = lean_st_ref_take(v___y_3743_);
lean_inc_ref(v___x_3745_);
v___x_3747_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3746_, v_e_3726_, v___x_3745_);
v___x_3748_ = lean_st_ref_put(v___y_3743_, v___x_3747_);
v___x_3749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3749_, 0, v___x_3745_);
return v___x_3749_;
}
v___jp_3751_:
{
lean_object* v___x_3754_; 
lean_inc_ref(v_admitConjunct_3725_);
lean_inc_ref(v_canContribute_3724_);
v___x_3754_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3724_, v_admitConjunct_3725_, v_fst_3752_, v_a_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
if (lean_ptr_tag(v___x_3754_) == 0)
{
lean_object* v_a_3755_; uint8_t v_supported_3756_; 
v_a_3755_ = lean_ctor_get(v___x_3754_, 0);
lean_inc(v_a_3755_);
lean_dec_ref_known(v___x_3754_, 1);
v_supported_3756_ = lean_ctor_get_uint8(v_a_3755_, 0);
lean_dec(v_a_3755_);
if (v_supported_3756_ == 0)
{
lean_dec_ref(v_snd_3753_);
lean_dec_ref(v_admitConjunct_3725_);
lean_dec_ref(v_canContribute_3724_);
v_supported_3742_ = v_supported_3756_;
v___y_3743_ = v_a_3727_;
goto v___jp_3741_;
}
else
{
lean_object* v___x_3757_; 
v___x_3757_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3724_, v_admitConjunct_3725_, v_snd_3753_, v_a_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
if (lean_ptr_tag(v___x_3757_) == 0)
{
lean_object* v_a_3758_; uint8_t v_supported_3759_; 
v_a_3758_ = lean_ctor_get(v___x_3757_, 0);
lean_inc(v_a_3758_);
lean_dec_ref_known(v___x_3757_, 1);
v_supported_3759_ = lean_ctor_get_uint8(v_a_3758_, 0);
lean_dec(v_a_3758_);
v_supported_3742_ = v_supported_3759_;
v___y_3743_ = v_a_3727_;
goto v___jp_3741_;
}
else
{
lean_dec_ref(v_e_3726_);
return v___x_3757_;
}
}
}
else
{
lean_dec_ref(v_snd_3753_);
lean_dec_ref(v_e_3726_);
lean_dec_ref(v_admitConjunct_3725_);
lean_dec_ref(v_canContribute_3724_);
return v___x_3754_;
}
}
v___jp_3760_:
{
lean_object* v___x_3762_; uint8_t v___x_3763_; 
lean_inc_ref(v_e_3726_);
v___x_3762_ = lean_apply_1(v_canContribute_3724_, v_e_3726_);
v___x_3763_ = lean_unbox(v___x_3762_);
v_supported_3742_ = v___x_3763_;
v___y_3743_ = v___y_3761_;
goto v___jp_3741_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(lean_object* v_canContribute_3810_, lean_object* v_admitConjunct_3811_, lean_object* v_c_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_){
_start:
{
lean_object* v___x_3827_; 
lean_inc_ref(v_c_3812_);
lean_inc_ref(v_admitConjunct_3811_);
v___x_3827_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3810_, v_admitConjunct_3811_, v_c_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_, v___y_3825_);
if (lean_ptr_tag(v___x_3827_) == 0)
{
lean_object* v_a_3828_; lean_object* v___x_3830_; uint8_t v_isShared_3831_; uint8_t v_isSharedCheck_3870_; 
v_a_3828_ = lean_ctor_get(v___x_3827_, 0);
v_isSharedCheck_3870_ = !lean_is_exclusive(v___x_3827_);
if (v_isSharedCheck_3870_ == 0)
{
v___x_3830_ = v___x_3827_;
v_isShared_3831_ = v_isSharedCheck_3870_;
goto v_resetjp_3829_;
}
else
{
lean_inc(v_a_3828_);
lean_dec(v___x_3827_);
v___x_3830_ = lean_box(0);
v_isShared_3831_ = v_isSharedCheck_3870_;
goto v_resetjp_3829_;
}
v_resetjp_3829_:
{
uint8_t v_supported_3832_; 
v_supported_3832_ = lean_ctor_get_uint8(v_a_3828_, 0);
if (v_supported_3832_ == 0)
{
lean_object* v___x_3833_; lean_object* v___x_3835_; 
lean_dec(v_a_3828_);
lean_dec_ref(v_c_3812_);
lean_dec_ref(v_admitConjunct_3811_);
v___x_3833_ = lean_box(v_supported_3832_);
if (v_isShared_3831_ == 0)
{
lean_ctor_set(v___x_3830_, 0, v___x_3833_);
v___x_3835_ = v___x_3830_;
goto v_reusejp_3834_;
}
else
{
lean_object* v_reuseFailAlloc_3836_; 
v_reuseFailAlloc_3836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3836_, 0, v___x_3833_);
v___x_3835_ = v_reuseFailAlloc_3836_;
goto v_reusejp_3834_;
}
v_reusejp_3834_:
{
return v___x_3835_;
}
}
else
{
uint8_t v_conjunct_3837_; lean_object* v___x_3839_; uint8_t v_isShared_3840_; uint8_t v_isSharedCheck_3869_; 
v_conjunct_3837_ = lean_ctor_get_uint8(v_a_3828_, 1);
v_isSharedCheck_3869_ = !lean_is_exclusive(v_a_3828_);
if (v_isSharedCheck_3869_ == 0)
{
v___x_3839_ = v_a_3828_;
v_isShared_3840_ = v_isSharedCheck_3869_;
goto v_resetjp_3838_;
}
else
{
lean_dec(v_a_3828_);
v___x_3839_ = lean_box(0);
v_isShared_3840_ = v_isSharedCheck_3869_;
goto v_resetjp_3838_;
}
v_resetjp_3838_:
{
switch(v_conjunct_3837_)
{
case 0:
{
uint8_t v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3844_; 
lean_del_object(v___x_3839_);
lean_dec_ref(v_c_3812_);
lean_dec_ref(v_admitConjunct_3811_);
v___x_3841_ = 0;
v___x_3842_ = lean_box(v___x_3841_);
if (v_isShared_3831_ == 0)
{
lean_ctor_set(v___x_3830_, 0, v___x_3842_);
v___x_3844_ = v___x_3830_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v___x_3842_);
v___x_3844_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
return v___x_3844_;
}
}
case 1:
{
lean_object* v___x_3846_; lean_object* v___x_3848_; 
lean_del_object(v___x_3839_);
lean_dec_ref(v_c_3812_);
lean_dec_ref(v_admitConjunct_3811_);
v___x_3846_ = lean_box(v_supported_3832_);
if (v_isShared_3831_ == 0)
{
lean_ctor_set(v___x_3830_, 0, v___x_3846_);
v___x_3848_ = v___x_3830_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v___x_3846_);
v___x_3848_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
return v___x_3848_;
}
}
default: 
{
lean_object* v___x_3850_; lean_object* v___f_3851_; lean_object* v___x_3852_; 
lean_del_object(v___x_3830_);
v___x_3850_ = lean_st_ref_get(v___y_3813_);
v___f_3851_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3851_, 0, v___x_3850_);
lean_inc(v___y_3825_);
lean_inc_ref(v___y_3824_);
lean_inc(v___y_3823_);
lean_inc_ref(v___y_3822_);
lean_inc(v___y_3821_);
lean_inc_ref(v___y_3820_);
lean_inc(v___y_3819_);
lean_inc_ref(v___y_3818_);
lean_inc(v___y_3817_);
lean_inc(v___y_3816_);
lean_inc(v___y_3815_);
lean_inc(v___y_3814_);
lean_inc_ref(v_c_3812_);
v___x_3852_ = lean_apply_15(v_admitConjunct_3811_, v_c_3812_, v___f_3851_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_, v___y_3825_, lean_box(0));
if (lean_ptr_tag(v___x_3852_) == 0)
{
lean_object* v_a_3853_; lean_object* v___x_3855_; uint8_t v_isShared_3856_; uint8_t v_isSharedCheck_3868_; 
v_a_3853_ = lean_ctor_get(v___x_3852_, 0);
v_isSharedCheck_3868_ = !lean_is_exclusive(v___x_3852_);
if (v_isSharedCheck_3868_ == 0)
{
v___x_3855_ = v___x_3852_;
v_isShared_3856_ = v_isSharedCheck_3868_;
goto v_resetjp_3854_;
}
else
{
lean_inc(v_a_3853_);
lean_dec(v___x_3852_);
v___x_3855_ = lean_box(0);
v_isShared_3856_ = v_isSharedCheck_3868_;
goto v_resetjp_3854_;
}
v_resetjp_3854_:
{
lean_object* v___x_3857_; uint8_t v___x_3858_; uint8_t v___x_3859_; lean_object* v___x_3861_; 
v___x_3857_ = lean_st_ref_take(v___y_3813_);
v___x_3858_ = lean_unbox(v_a_3853_);
v___x_3859_ = l_Lean_Bool_toLBool(v___x_3858_);
if (v_isShared_3840_ == 0)
{
v___x_3861_ = v___x_3839_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3867_; 
v_reuseFailAlloc_3867_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_3867_, 0, v_supported_3832_);
v___x_3861_ = v_reuseFailAlloc_3867_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3865_; 
lean_ctor_set_uint8(v___x_3861_, 1, v___x_3859_);
v___x_3862_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3857_, v_c_3812_, v___x_3861_);
v___x_3863_ = lean_st_ref_put(v___y_3813_, v___x_3862_);
if (v_isShared_3856_ == 0)
{
v___x_3865_ = v___x_3855_;
goto v_reusejp_3864_;
}
else
{
lean_object* v_reuseFailAlloc_3866_; 
v_reuseFailAlloc_3866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3866_, 0, v_a_3853_);
v___x_3865_ = v_reuseFailAlloc_3866_;
goto v_reusejp_3864_;
}
v_reusejp_3864_:
{
return v___x_3865_;
}
}
}
}
else
{
lean_del_object(v___x_3839_);
lean_dec_ref(v_c_3812_);
return v___x_3852_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3871_; lean_object* v___x_3873_; uint8_t v_isShared_3874_; uint8_t v_isSharedCheck_3878_; 
lean_dec_ref(v_c_3812_);
lean_dec_ref(v_admitConjunct_3811_);
v_a_3871_ = lean_ctor_get(v___x_3827_, 0);
v_isSharedCheck_3878_ = !lean_is_exclusive(v___x_3827_);
if (v_isSharedCheck_3878_ == 0)
{
v___x_3873_ = v___x_3827_;
v_isShared_3874_ = v_isSharedCheck_3878_;
goto v_resetjp_3872_;
}
else
{
lean_inc(v_a_3871_);
lean_dec(v___x_3827_);
v___x_3873_ = lean_box(0);
v_isShared_3874_ = v_isSharedCheck_3878_;
goto v_resetjp_3872_;
}
v_resetjp_3872_:
{
lean_object* v___x_3876_; 
if (v_isShared_3874_ == 0)
{
v___x_3876_ = v___x_3873_;
goto v_reusejp_3875_;
}
else
{
lean_object* v_reuseFailAlloc_3877_; 
v_reuseFailAlloc_3877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3877_, 0, v_a_3871_);
v___x_3876_ = v_reuseFailAlloc_3877_;
goto v_reusejp_3875_;
}
v_reusejp_3875_:
{
return v___x_3876_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1___boxed(lean_object** _args){
lean_object* v_canContribute_3879_ = _args[0];
lean_object* v_admitConjunct_3880_ = _args[1];
lean_object* v_c_3881_ = _args[2];
lean_object* v___y_3882_ = _args[3];
lean_object* v___y_3883_ = _args[4];
lean_object* v___y_3884_ = _args[5];
lean_object* v___y_3885_ = _args[6];
lean_object* v___y_3886_ = _args[7];
lean_object* v___y_3887_ = _args[8];
lean_object* v___y_3888_ = _args[9];
lean_object* v___y_3889_ = _args[10];
lean_object* v___y_3890_ = _args[11];
lean_object* v___y_3891_ = _args[12];
lean_object* v___y_3892_ = _args[13];
lean_object* v___y_3893_ = _args[14];
lean_object* v___y_3894_ = _args[15];
lean_object* v___y_3895_ = _args[16];
_start:
{
lean_object* v_res_3896_; 
v_res_3896_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3879_, v_admitConjunct_3880_, v_c_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_, v___y_3891_, v___y_3892_, v___y_3893_, v___y_3894_);
lean_dec(v___y_3894_);
lean_dec_ref(v___y_3893_);
lean_dec(v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec(v___y_3886_);
lean_dec(v___y_3885_);
lean_dec(v___y_3884_);
lean_dec(v___y_3883_);
lean_dec(v___y_3882_);
return v_res_3896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_canContribute_3897_ = _args[0];
lean_object* v_admitConjunct_3898_ = _args[1];
lean_object* v_e_3899_ = _args[2];
lean_object* v_a_3900_ = _args[3];
lean_object* v___y_3901_ = _args[4];
lean_object* v___y_3902_ = _args[5];
lean_object* v___y_3903_ = _args[6];
lean_object* v___y_3904_ = _args[7];
lean_object* v___y_3905_ = _args[8];
lean_object* v___y_3906_ = _args[9];
lean_object* v___y_3907_ = _args[10];
lean_object* v___y_3908_ = _args[11];
lean_object* v___y_3909_ = _args[12];
lean_object* v___y_3910_ = _args[13];
lean_object* v___y_3911_ = _args[14];
lean_object* v___y_3912_ = _args[15];
lean_object* v___y_3913_ = _args[16];
_start:
{
lean_object* v_res_3914_; 
v_res_3914_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3897_, v_admitConjunct_3898_, v_e_3899_, v_a_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_);
lean_dec(v___y_3912_);
lean_dec_ref(v___y_3911_);
lean_dec(v___y_3910_);
lean_dec_ref(v___y_3909_);
lean_dec(v___y_3908_);
lean_dec_ref(v___y_3907_);
lean_dec(v___y_3906_);
lean_dec_ref(v___y_3905_);
lean_dec(v___y_3904_);
lean_dec(v___y_3903_);
lean_dec(v___y_3902_);
lean_dec(v___y_3901_);
lean_dec(v_a_3900_);
return v_res_3914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(lean_object* v_val_3915_, lean_object* v_empty_3916_, lean_object* v_c_3917_){
_start:
{
lean_object* v___x_3918_; uint8_t v_supported_3919_; 
v___x_3918_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3915_, v_c_3917_);
v_supported_3919_ = lean_ctor_get_uint8(v___x_3918_, 0);
lean_dec_ref(v___x_3918_);
if (v_supported_3919_ == 0)
{
lean_object* v___x_3920_; 
v___x_3920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3920_, 0, v_empty_3916_);
return v___x_3920_;
}
else
{
lean_object* v___x_3921_; 
lean_dec(v_empty_3916_);
v___x_3921_ = lean_box(0);
return v___x_3921_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed(lean_object* v_val_3922_, lean_object* v_empty_3923_, lean_object* v_c_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(v_val_3922_, v_empty_3923_, v_c_3924_);
lean_dec_ref(v_c_3924_);
lean_dec_ref(v_val_3922_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(lean_object* v_atom_3926_, lean_object* v_and_3927_, lean_object* v_or_3928_, lean_object* v_skip_x3f_3929_, lean_object* v_skipConjunct_x3f_3930_, lean_object* v_finishOr_x3f_3931_, lean_object* v_e_3932_, lean_object* v_a_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_){
_start:
{
lean_object* v_a_3948_; lean_object* v___x_3953_; lean_object* v___x_3954_; 
v___x_3953_ = lean_st_ref_get(v_a_3933_);
v___x_3954_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3953_, v_e_3932_);
lean_dec(v___x_3953_);
if (!lean_is_scalar(v___x_3954_))
{
lean_object* v_val_3996_; lean_object* v___x_3998_; uint8_t v_isShared_3999_; uint8_t v_isSharedCheck_4003_; 
lean_dec_ref(v_e_3932_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_dec_ref(v_atom_3926_);
v_val_3996_ = lean_ctor_get(v___x_3954_, 0);
v_isSharedCheck_4003_ = !lean_is_exclusive(v___x_3954_);
if (v_isSharedCheck_4003_ == 0)
{
v___x_3998_ = v___x_3954_;
v_isShared_3999_ = v_isSharedCheck_4003_;
goto v_resetjp_3997_;
}
else
{
lean_inc(v_val_3996_);
lean_dec(v___x_3954_);
v___x_3998_ = lean_box(0);
v_isShared_3999_ = v_isSharedCheck_4003_;
goto v_resetjp_3997_;
}
v_resetjp_3997_:
{
lean_object* v___x_4001_; 
if (v_isShared_3999_ == 0)
{
lean_ctor_set_tag(v___x_3998_, 0);
v___x_4001_ = v___x_3998_;
goto v_reusejp_4000_;
}
else
{
lean_object* v_reuseFailAlloc_4002_; 
v_reuseFailAlloc_4002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4002_, 0, v_val_3996_);
v___x_4001_ = v_reuseFailAlloc_4002_;
goto v_reusejp_4000_;
}
v_reusejp_4000_:
{
return v___x_4001_;
}
}
}
else
{
lean_object* v___x_3955_; 
lean_inc_ref(v_skip_x3f_3929_);
lean_inc_ref(v_e_3932_);
v___x_3955_ = lean_apply_1(v_skip_x3f_3929_, v_e_3932_);
if (lean_obj_tag(v___x_3955_) == 1)
{
lean_object* v_val_3956_; lean_object* v___x_3958_; uint8_t v_isShared_3959_; uint8_t v_isSharedCheck_3966_; 
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_dec_ref(v_atom_3926_);
v_val_3956_ = lean_ctor_get(v___x_3955_, 0);
v_isSharedCheck_3966_ = !lean_is_exclusive(v___x_3955_);
if (v_isSharedCheck_3966_ == 0)
{
v___x_3958_ = v___x_3955_;
v_isShared_3959_ = v_isSharedCheck_3966_;
goto v_resetjp_3957_;
}
else
{
lean_inc(v_val_3956_);
lean_dec(v___x_3955_);
v___x_3958_ = lean_box(0);
v_isShared_3959_ = v_isSharedCheck_3966_;
goto v_resetjp_3957_;
}
v_resetjp_3957_:
{
lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3964_; 
v___x_3960_ = lean_st_ref_take(v_a_3933_);
lean_inc(v_val_3956_);
v___x_3961_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3960_, v_e_3932_, v_val_3956_);
v___x_3962_ = lean_st_ref_put(v_a_3933_, v___x_3961_);
if (v_isShared_3959_ == 0)
{
lean_ctor_set_tag(v___x_3958_, 0);
v___x_3964_ = v___x_3958_;
goto v_reusejp_3963_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v_val_3956_);
v___x_3964_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3963_;
}
v_reusejp_3963_:
{
return v___x_3964_;
}
}
}
else
{
lean_object* v___x_3967_; uint8_t v___x_3968_; 
lean_dec(v___x_3955_);
v___x_3967_ = l_Lean_Expr_cleanupAnnotations(v_e_3932_);
v___x_3968_ = l_Lean_Expr_isApp(v___x_3967_);
if (v___x_3968_ == 0)
{
lean_object* v___x_3969_; 
lean_dec_ref(v___x_3967_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc_ref(v___y_3940_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
lean_inc(v___y_3937_);
lean_inc(v___y_3936_);
lean_inc(v___y_3935_);
lean_inc(v___y_3934_);
lean_inc_ref(v_e_3932_);
v___x_3969_ = lean_apply_14(v_atom_3926_, v_e_3932_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, lean_box(0));
if (lean_ptr_tag(v___x_3969_) == 0)
{
lean_object* v_a_3970_; 
v_a_3970_ = lean_ctor_get(v___x_3969_, 0);
lean_inc(v_a_3970_);
lean_dec_ref_known(v___x_3969_, 1);
v_a_3948_ = v_a_3970_;
goto v___jp_3947_;
}
else
{
lean_dec_ref(v_e_3932_);
return v___x_3969_;
}
}
else
{
lean_object* v___x_3971_; uint8_t v___x_3972_; 
v___x_3971_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3967_);
v___x_3972_ = l_Lean_Expr_isApp(v___x_3971_);
if (v___x_3972_ == 0)
{
lean_object* v___x_3973_; 
lean_dec_ref(v___x_3971_);
lean_dec_ref(v___x_3967_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc_ref(v___y_3940_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
lean_inc(v___y_3937_);
lean_inc(v___y_3936_);
lean_inc(v___y_3935_);
lean_inc(v___y_3934_);
lean_inc_ref(v_e_3932_);
v___x_3973_ = lean_apply_14(v_atom_3926_, v_e_3932_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, lean_box(0));
if (lean_ptr_tag(v___x_3973_) == 0)
{
lean_object* v_a_3974_; 
v_a_3974_ = lean_ctor_get(v___x_3973_, 0);
lean_inc(v_a_3974_);
lean_dec_ref_known(v___x_3973_, 1);
v_a_3948_ = v_a_3974_;
goto v___jp_3947_;
}
else
{
lean_dec_ref(v_e_3932_);
return v___x_3973_;
}
}
else
{
lean_object* v_arg_3975_; lean_object* v_arg_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; uint8_t v___x_3979_; 
v_arg_3975_ = lean_ctor_get(v___x_3967_, 1);
lean_inc_ref(v_arg_3975_);
lean_dec_ref(v___x_3967_);
v_arg_3976_ = lean_ctor_get(v___x_3971_, 1);
lean_inc_ref(v_arg_3976_);
v___x_3977_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3971_);
lean_dec_ref(v___x_3971_);
v___x_3978_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3979_ = l_Lean_Expr_isConstOf(v___x_3977_, v___x_3978_);
if (v___x_3979_ == 0)
{
lean_object* v___x_3980_; uint8_t v___x_3981_; 
v___x_3980_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3981_ = l_Lean_Expr_isConstOf(v___x_3977_, v___x_3980_);
lean_dec_ref(v___x_3977_);
if (v___x_3981_ == 0)
{
lean_object* v___x_3982_; 
lean_dec_ref(v_arg_3976_);
lean_dec_ref(v_arg_3975_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc_ref(v___y_3940_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
lean_inc(v___y_3937_);
lean_inc(v___y_3936_);
lean_inc(v___y_3935_);
lean_inc(v___y_3934_);
lean_inc_ref(v_e_3932_);
v___x_3982_ = lean_apply_14(v_atom_3926_, v_e_3932_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, lean_box(0));
if (lean_ptr_tag(v___x_3982_) == 0)
{
lean_object* v_a_3983_; 
v_a_3983_ = lean_ctor_get(v___x_3982_, 0);
lean_inc(v_a_3983_);
lean_dec_ref_known(v___x_3982_, 1);
v_a_3948_ = v_a_3983_;
goto v___jp_3947_;
}
else
{
lean_dec_ref(v_e_3932_);
return v___x_3982_;
}
}
else
{
lean_object* v___x_3984_; 
lean_inc_ref(v_finishOr_x3f_3931_);
lean_inc_ref(v_skip_x3f_3929_);
lean_inc(v_or_3928_);
lean_inc(v_and_3927_);
lean_inc_ref(v_atom_3926_);
lean_inc_ref(v_skipConjunct_x3f_3930_);
v___x_3984_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3930_, v_atom_3926_, v_and_3927_, v_or_3928_, v_skip_x3f_3929_, v_finishOr_x3f_3931_, v_arg_3976_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_);
if (lean_ptr_tag(v___x_3984_) == 0)
{
lean_object* v_a_3985_; lean_object* v___x_3986_; 
v_a_3985_ = lean_ctor_get(v___x_3984_, 0);
lean_inc(v_a_3985_);
lean_dec_ref_known(v___x_3984_, 1);
lean_inc(v_and_3927_);
v___x_3986_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3930_, v_atom_3926_, v_and_3927_, v_or_3928_, v_skip_x3f_3929_, v_finishOr_x3f_3931_, v_arg_3975_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_);
if (lean_ptr_tag(v___x_3986_) == 0)
{
lean_object* v_a_3987_; lean_object* v___x_3988_; 
v_a_3987_ = lean_ctor_get(v___x_3986_, 0);
lean_inc(v_a_3987_);
lean_dec_ref_known(v___x_3986_, 1);
v___x_3988_ = lean_apply_2(v_and_3927_, v_a_3985_, v_a_3987_);
v_a_3948_ = v___x_3988_;
goto v___jp_3947_;
}
else
{
lean_dec(v_a_3985_);
lean_dec_ref(v_e_3932_);
lean_dec(v_and_3927_);
return v___x_3986_;
}
}
else
{
lean_dec_ref(v_arg_3975_);
lean_dec_ref(v_e_3932_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_dec_ref(v_atom_3926_);
return v___x_3984_;
}
}
}
else
{
lean_object* v___x_3989_; 
lean_dec_ref(v___x_3977_);
lean_inc_ref(v_finishOr_x3f_3931_);
lean_inc_ref(v_skipConjunct_x3f_3930_);
lean_inc_ref(v_skip_x3f_3929_);
lean_inc(v_or_3928_);
lean_inc(v_and_3927_);
lean_inc_ref(v_atom_3926_);
v___x_3989_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3926_, v_and_3927_, v_or_3928_, v_skip_x3f_3929_, v_skipConjunct_x3f_3930_, v_finishOr_x3f_3931_, v_arg_3976_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_);
if (lean_ptr_tag(v___x_3989_) == 0)
{
lean_object* v_a_3990_; lean_object* v___x_3991_; 
v_a_3990_ = lean_ctor_get(v___x_3989_, 0);
lean_inc_n(v_a_3990_, 2);
lean_dec_ref_known(v___x_3989_, 1);
lean_inc_ref(v_finishOr_x3f_3931_);
v___x_3991_ = lean_apply_1(v_finishOr_x3f_3931_, v_a_3990_);
if (lean_obj_tag(v___x_3991_) == 1)
{
lean_object* v_val_3992_; 
lean_dec(v_a_3990_);
lean_dec_ref(v_arg_3975_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_dec_ref(v_atom_3926_);
v_val_3992_ = lean_ctor_get(v___x_3991_, 0);
lean_inc(v_val_3992_);
lean_dec_ref_known(v___x_3991_, 1);
v_a_3948_ = v_val_3992_;
goto v___jp_3947_;
}
else
{
lean_object* v___x_3993_; 
lean_dec(v___x_3991_);
lean_inc(v_or_3928_);
v___x_3993_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3926_, v_and_3927_, v_or_3928_, v_skip_x3f_3929_, v_skipConjunct_x3f_3930_, v_finishOr_x3f_3931_, v_arg_3975_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_);
if (lean_ptr_tag(v___x_3993_) == 0)
{
lean_object* v_a_3994_; lean_object* v___x_3995_; 
v_a_3994_ = lean_ctor_get(v___x_3993_, 0);
lean_inc(v_a_3994_);
lean_dec_ref_known(v___x_3993_, 1);
v___x_3995_ = lean_apply_2(v_or_3928_, v_a_3990_, v_a_3994_);
v_a_3948_ = v___x_3995_;
goto v___jp_3947_;
}
else
{
lean_dec(v_a_3990_);
lean_dec_ref(v_e_3932_);
lean_dec(v_or_3928_);
return v___x_3993_;
}
}
}
else
{
lean_dec_ref(v_arg_3975_);
lean_dec_ref(v_e_3932_);
lean_dec_ref(v_finishOr_x3f_3931_);
lean_dec_ref(v_skipConjunct_x3f_3930_);
lean_dec_ref(v_skip_x3f_3929_);
lean_dec(v_or_3928_);
lean_dec(v_and_3927_);
lean_dec_ref(v_atom_3926_);
return v___x_3989_;
}
}
}
}
}
}
v___jp_3947_:
{
lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___x_3949_ = lean_st_ref_take(v_a_3933_);
lean_inc(v_a_3948_);
v___x_3950_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3949_, v_e_3932_, v_a_3948_);
v___x_3951_ = lean_st_ref_put(v_a_3933_, v___x_3950_);
v___x_3952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3952_, 0, v_a_3948_);
return v___x_3952_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(lean_object* v_skipConjunct_x3f_4004_, lean_object* v_atom_4005_, lean_object* v_and_4006_, lean_object* v_or_4007_, lean_object* v_skip_x3f_4008_, lean_object* v_finishOr_x3f_4009_, lean_object* v_e_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_){
_start:
{
lean_object* v___x_4025_; 
lean_inc_ref(v_skipConjunct_x3f_4004_);
lean_inc_ref(v_e_4010_);
v___x_4025_ = lean_apply_1(v_skipConjunct_x3f_4004_, v_e_4010_);
if (lean_obj_tag(v___x_4025_) == 1)
{
lean_object* v_val_4026_; lean_object* v___x_4028_; uint8_t v_isShared_4029_; uint8_t v_isSharedCheck_4033_; 
lean_dec_ref(v_e_4010_);
lean_dec_ref(v_finishOr_x3f_4009_);
lean_dec_ref(v_skip_x3f_4008_);
lean_dec(v_or_4007_);
lean_dec(v_and_4006_);
lean_dec_ref(v_atom_4005_);
lean_dec_ref(v_skipConjunct_x3f_4004_);
v_val_4026_ = lean_ctor_get(v___x_4025_, 0);
v_isSharedCheck_4033_ = !lean_is_exclusive(v___x_4025_);
if (v_isSharedCheck_4033_ == 0)
{
v___x_4028_ = v___x_4025_;
v_isShared_4029_ = v_isSharedCheck_4033_;
goto v_resetjp_4027_;
}
else
{
lean_inc(v_val_4026_);
lean_dec(v___x_4025_);
v___x_4028_ = lean_box(0);
v_isShared_4029_ = v_isSharedCheck_4033_;
goto v_resetjp_4027_;
}
v_resetjp_4027_:
{
lean_object* v___x_4031_; 
if (v_isShared_4029_ == 0)
{
lean_ctor_set_tag(v___x_4028_, 0);
v___x_4031_ = v___x_4028_;
goto v_reusejp_4030_;
}
else
{
lean_object* v_reuseFailAlloc_4032_; 
v_reuseFailAlloc_4032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4032_, 0, v_val_4026_);
v___x_4031_ = v_reuseFailAlloc_4032_;
goto v_reusejp_4030_;
}
v_reusejp_4030_:
{
return v___x_4031_;
}
}
}
else
{
lean_object* v___x_4034_; 
lean_dec(v___x_4025_);
v___x_4034_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4005_, v_and_4006_, v_or_4007_, v_skip_x3f_4008_, v_skipConjunct_x3f_4004_, v_finishOr_x3f_4009_, v_e_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
return v___x_4034_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_4035_ = _args[0];
lean_object* v_atom_4036_ = _args[1];
lean_object* v_and_4037_ = _args[2];
lean_object* v_or_4038_ = _args[3];
lean_object* v_skip_x3f_4039_ = _args[4];
lean_object* v_finishOr_x3f_4040_ = _args[5];
lean_object* v_e_4041_ = _args[6];
lean_object* v___y_4042_ = _args[7];
lean_object* v___y_4043_ = _args[8];
lean_object* v___y_4044_ = _args[9];
lean_object* v___y_4045_ = _args[10];
lean_object* v___y_4046_ = _args[11];
lean_object* v___y_4047_ = _args[12];
lean_object* v___y_4048_ = _args[13];
lean_object* v___y_4049_ = _args[14];
lean_object* v___y_4050_ = _args[15];
lean_object* v___y_4051_ = _args[16];
lean_object* v___y_4052_ = _args[17];
lean_object* v___y_4053_ = _args[18];
lean_object* v___y_4054_ = _args[19];
lean_object* v___y_4055_ = _args[20];
_start:
{
lean_object* v_res_4056_; 
v_res_4056_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_4035_, v_atom_4036_, v_and_4037_, v_or_4038_, v_skip_x3f_4039_, v_finishOr_x3f_4040_, v_e_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_);
lean_dec(v___y_4054_);
lean_dec_ref(v___y_4053_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec(v___y_4045_);
lean_dec(v___y_4044_);
lean_dec(v___y_4043_);
lean_dec(v___y_4042_);
return v_res_4056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_atom_4057_ = _args[0];
lean_object* v_and_4058_ = _args[1];
lean_object* v_or_4059_ = _args[2];
lean_object* v_skip_x3f_4060_ = _args[3];
lean_object* v_skipConjunct_x3f_4061_ = _args[4];
lean_object* v_finishOr_x3f_4062_ = _args[5];
lean_object* v_e_4063_ = _args[6];
lean_object* v_a_4064_ = _args[7];
lean_object* v___y_4065_ = _args[8];
lean_object* v___y_4066_ = _args[9];
lean_object* v___y_4067_ = _args[10];
lean_object* v___y_4068_ = _args[11];
lean_object* v___y_4069_ = _args[12];
lean_object* v___y_4070_ = _args[13];
lean_object* v___y_4071_ = _args[14];
lean_object* v___y_4072_ = _args[15];
lean_object* v___y_4073_ = _args[16];
lean_object* v___y_4074_ = _args[17];
lean_object* v___y_4075_ = _args[18];
lean_object* v___y_4076_ = _args[19];
lean_object* v___y_4077_ = _args[20];
_start:
{
lean_object* v_res_4078_; 
v_res_4078_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4057_, v_and_4058_, v_or_4059_, v_skip_x3f_4060_, v_skipConjunct_x3f_4061_, v_finishOr_x3f_4062_, v_e_4063_, v_a_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_);
lean_dec(v___y_4076_);
lean_dec_ref(v___y_4075_);
lean_dec(v___y_4074_);
lean_dec_ref(v___y_4073_);
lean_dec(v___y_4072_);
lean_dec_ref(v___y_4071_);
lean_dec(v___y_4070_);
lean_dec_ref(v___y_4069_);
lean_dec(v___y_4068_);
lean_dec(v___y_4067_);
lean_dec(v___y_4066_);
lean_dec(v___y_4065_);
lean_dec(v_a_4064_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(lean_object* v_00_u03c3_4079_, lean_object* v_inst_4080_, lean_object* v_atom_4081_, lean_object* v_and_4082_, lean_object* v_or_4083_, lean_object* v_skip_x3f_4084_, lean_object* v_skipConjunct_x3f_4085_, lean_object* v_finishOr_x3f_4086_, lean_object* v_e_4087_, lean_object* v_a_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_){
_start:
{
lean_object* v___x_4102_; 
v___x_4102_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4081_, v_and_4082_, v_or_4083_, v_skip_x3f_4084_, v_skipConjunct_x3f_4085_, v_finishOr_x3f_4086_, v_e_4087_, v_a_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_);
return v___x_4102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03c3_4103_ = _args[0];
lean_object* v_inst_4104_ = _args[1];
lean_object* v_atom_4105_ = _args[2];
lean_object* v_and_4106_ = _args[3];
lean_object* v_or_4107_ = _args[4];
lean_object* v_skip_x3f_4108_ = _args[5];
lean_object* v_skipConjunct_x3f_4109_ = _args[6];
lean_object* v_finishOr_x3f_4110_ = _args[7];
lean_object* v_e_4111_ = _args[8];
lean_object* v_a_4112_ = _args[9];
lean_object* v___y_4113_ = _args[10];
lean_object* v___y_4114_ = _args[11];
lean_object* v___y_4115_ = _args[12];
lean_object* v___y_4116_ = _args[13];
lean_object* v___y_4117_ = _args[14];
lean_object* v___y_4118_ = _args[15];
lean_object* v___y_4119_ = _args[16];
lean_object* v___y_4120_ = _args[17];
lean_object* v___y_4121_ = _args[18];
lean_object* v___y_4122_ = _args[19];
lean_object* v___y_4123_ = _args[20];
lean_object* v___y_4124_ = _args[21];
lean_object* v___y_4125_ = _args[22];
_start:
{
lean_object* v_res_4126_; 
v_res_4126_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(v_00_u03c3_4103_, v_inst_4104_, v_atom_4105_, v_and_4106_, v_or_4107_, v_skip_x3f_4108_, v_skipConjunct_x3f_4109_, v_finishOr_x3f_4110_, v_e_4111_, v_a_4112_, v___y_4113_, v___y_4114_, v___y_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec(v___y_4118_);
lean_dec_ref(v___y_4117_);
lean_dec(v___y_4116_);
lean_dec(v___y_4115_);
lean_dec(v___y_4114_);
lean_dec(v___y_4113_);
lean_dec(v_a_4112_);
return v_res_4126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0(lean_object* v_isEmpty_4127_, lean_object* v_empty_4128_, lean_object* v_x_4129_){
_start:
{
lean_object* v___x_4130_; uint8_t v___x_4131_; 
v___x_4130_ = lean_apply_1(v_isEmpty_4127_, v_x_4129_);
v___x_4131_ = lean_unbox(v___x_4130_);
if (v___x_4131_ == 0)
{
lean_object* v___x_4132_; 
lean_dec(v_empty_4128_);
v___x_4132_ = lean_box(0);
return v___x_4132_;
}
else
{
lean_object* v___x_4133_; 
v___x_4133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4133_, 0, v_empty_4128_);
return v___x_4133_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; 
v___x_4134_ = lean_box(0);
v___x_4135_ = lean_unsigned_to_nat(16u);
v___x_4136_ = lean_mk_array(v___x_4135_, v___x_4134_);
return v___x_4136_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; 
v___x_4137_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0);
v___x_4138_ = lean_unsigned_to_nat(0u);
v___x_4139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4139_, 0, v___x_4138_);
lean_ctor_set(v___x_4139_, 1, v___x_4137_);
return v___x_4139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(lean_object* v_x_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_){
_start:
{
lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; 
v___x_4154_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4155_ = lean_st_mk_ref(v___x_4154_);
lean_inc(v___y_4152_);
lean_inc_ref(v___y_4151_);
lean_inc(v___y_4150_);
lean_inc_ref(v___y_4149_);
lean_inc(v___y_4148_);
lean_inc_ref(v___y_4147_);
lean_inc(v___y_4146_);
lean_inc_ref(v___y_4145_);
lean_inc(v___y_4144_);
lean_inc(v___y_4143_);
lean_inc(v___y_4142_);
lean_inc(v___y_4141_);
lean_inc(v___x_4155_);
v___x_4156_ = lean_apply_14(v_x_4140_, v___x_4155_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, lean_box(0));
if (lean_ptr_tag(v___x_4156_) == 0)
{
lean_object* v_a_4157_; lean_object* v___x_4159_; uint8_t v_isShared_4160_; uint8_t v_isSharedCheck_4166_; 
v_a_4157_ = lean_ctor_get(v___x_4156_, 0);
v_isSharedCheck_4166_ = !lean_is_exclusive(v___x_4156_);
if (v_isSharedCheck_4166_ == 0)
{
v___x_4159_ = v___x_4156_;
v_isShared_4160_ = v_isSharedCheck_4166_;
goto v_resetjp_4158_;
}
else
{
lean_inc(v_a_4157_);
lean_dec(v___x_4156_);
v___x_4159_ = lean_box(0);
v_isShared_4160_ = v_isSharedCheck_4166_;
goto v_resetjp_4158_;
}
v_resetjp_4158_:
{
lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4164_; 
v___x_4161_ = lean_st_ref_get(v___x_4155_);
lean_dec(v___x_4155_);
v___x_4162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4162_, 0, v_a_4157_);
lean_ctor_set(v___x_4162_, 1, v___x_4161_);
if (v_isShared_4160_ == 0)
{
lean_ctor_set(v___x_4159_, 0, v___x_4162_);
v___x_4164_ = v___x_4159_;
goto v_reusejp_4163_;
}
else
{
lean_object* v_reuseFailAlloc_4165_; 
v_reuseFailAlloc_4165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4165_, 0, v___x_4162_);
v___x_4164_ = v_reuseFailAlloc_4165_;
goto v_reusejp_4163_;
}
v_reusejp_4163_:
{
return v___x_4164_;
}
}
}
else
{
lean_object* v_a_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4174_; 
lean_dec(v___x_4155_);
v_a_4167_ = lean_ctor_get(v___x_4156_, 0);
v_isSharedCheck_4174_ = !lean_is_exclusive(v___x_4156_);
if (v_isSharedCheck_4174_ == 0)
{
v___x_4169_ = v___x_4156_;
v_isShared_4170_ = v_isSharedCheck_4174_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_a_4167_);
lean_dec(v___x_4156_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4174_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v___x_4172_; 
if (v_isShared_4170_ == 0)
{
v___x_4172_ = v___x_4169_;
goto v_reusejp_4171_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v_a_4167_);
v___x_4172_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4171_;
}
v_reusejp_4171_:
{
return v___x_4172_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___boxed(lean_object* v_x_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_){
_start:
{
lean_object* v_res_4189_; 
v_res_4189_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_);
lean_dec(v___y_4187_);
lean_dec_ref(v___y_4186_);
lean_dec(v___y_4185_);
lean_dec_ref(v___y_4184_);
lean_dec(v___y_4183_);
lean_dec_ref(v___y_4182_);
lean_dec(v___y_4181_);
lean_dec_ref(v___y_4180_);
lean_dec(v___y_4179_);
lean_dec(v___y_4178_);
lean_dec(v___y_4177_);
lean_dec(v___y_4176_);
return v_res_4189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(lean_object* v_canContribute_4190_, lean_object* v_empty_4191_, lean_object* v_isEmpty_4192_, lean_object* v_atom_4193_, lean_object* v_and_4194_, lean_object* v_or_4195_, lean_object* v_e_4196_, lean_object* v_admitConjunct_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_){
_start:
{
lean_object* v_finishOr_x3f_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; 
lean_inc(v_empty_4191_);
v_finishOr_x3f_4211_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v_finishOr_x3f_4211_, 0, v_isEmpty_4192_);
lean_closure_set(v_finishOr_x3f_4211_, 1, v_empty_4191_);
v___x_4212_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4213_ = lean_st_mk_ref(v___x_4212_);
lean_inc_ref(v_e_4196_);
v___x_4214_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_4190_, v_admitConjunct_4197_, v_e_4196_, v___x_4213_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_);
if (lean_ptr_tag(v___x_4214_) == 0)
{
lean_object* v_a_4215_; lean_object* v___x_4217_; uint8_t v_isShared_4218_; uint8_t v_isSharedCheck_4230_; 
v_a_4215_ = lean_ctor_get(v___x_4214_, 0);
v_isSharedCheck_4230_ = !lean_is_exclusive(v___x_4214_);
if (v_isSharedCheck_4230_ == 0)
{
v___x_4217_ = v___x_4214_;
v_isShared_4218_ = v_isSharedCheck_4230_;
goto v_resetjp_4216_;
}
else
{
lean_inc(v_a_4215_);
lean_dec(v___x_4214_);
v___x_4217_ = lean_box(0);
v_isShared_4218_ = v_isSharedCheck_4230_;
goto v_resetjp_4216_;
}
v_resetjp_4216_:
{
lean_object* v___x_4219_; uint8_t v_supported_4220_; 
v___x_4219_ = lean_st_ref_get(v___x_4213_);
lean_dec(v___x_4213_);
v_supported_4220_ = lean_ctor_get_uint8(v_a_4215_, 0);
lean_dec(v_a_4215_);
if (v_supported_4220_ == 0)
{
lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4224_; 
lean_dec(v___x_4219_);
lean_dec_ref(v_finishOr_x3f_4211_);
lean_dec(v_or_4195_);
lean_dec(v_and_4194_);
lean_dec_ref(v_atom_4193_);
lean_inc(v_empty_4191_);
v___x_4221_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_4212_, v_e_4196_, v_empty_4191_);
v___x_4222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4222_, 0, v_empty_4191_);
lean_ctor_set(v___x_4222_, 1, v___x_4221_);
if (v_isShared_4218_ == 0)
{
lean_ctor_set(v___x_4217_, 0, v___x_4222_);
v___x_4224_ = v___x_4217_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v___x_4222_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
return v___x_4224_;
}
}
else
{
lean_object* v_skip_x3f_4226_; lean_object* v_skipConjunct_x3f_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; 
lean_del_object(v___x_4217_);
lean_inc(v_empty_4191_);
lean_inc(v___x_4219_);
v_skip_x3f_4226_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v_skip_x3f_4226_, 0, v___x_4219_);
lean_closure_set(v_skip_x3f_4226_, 1, v_empty_4191_);
v_skipConjunct_x3f_4227_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v_skipConjunct_x3f_4227_, 0, v___x_4219_);
lean_closure_set(v_skipConjunct_x3f_4227_, 1, v_empty_4191_);
v___x_4228_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed), 23, 9);
lean_closure_set(v___x_4228_, 0, lean_box(0));
lean_closure_set(v___x_4228_, 1, lean_box(0));
lean_closure_set(v___x_4228_, 2, v_atom_4193_);
lean_closure_set(v___x_4228_, 3, v_and_4194_);
lean_closure_set(v___x_4228_, 4, v_or_4195_);
lean_closure_set(v___x_4228_, 5, v_skip_x3f_4226_);
lean_closure_set(v___x_4228_, 6, v_skipConjunct_x3f_4227_);
lean_closure_set(v___x_4228_, 7, v_finishOr_x3f_4211_);
lean_closure_set(v___x_4228_, 8, v_e_4196_);
v___x_4229_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v___x_4228_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_);
return v___x_4229_;
}
}
}
else
{
lean_object* v_a_4231_; lean_object* v___x_4233_; uint8_t v_isShared_4234_; uint8_t v_isSharedCheck_4238_; 
lean_dec(v___x_4213_);
lean_dec_ref(v_finishOr_x3f_4211_);
lean_dec_ref(v_e_4196_);
lean_dec(v_or_4195_);
lean_dec(v_and_4194_);
lean_dec_ref(v_atom_4193_);
lean_dec(v_empty_4191_);
v_a_4231_ = lean_ctor_get(v___x_4214_, 0);
v_isSharedCheck_4238_ = !lean_is_exclusive(v___x_4214_);
if (v_isSharedCheck_4238_ == 0)
{
v___x_4233_ = v___x_4214_;
v_isShared_4234_ = v_isSharedCheck_4238_;
goto v_resetjp_4232_;
}
else
{
lean_inc(v_a_4231_);
lean_dec(v___x_4214_);
v___x_4233_ = lean_box(0);
v_isShared_4234_ = v_isSharedCheck_4238_;
goto v_resetjp_4232_;
}
v_resetjp_4232_:
{
lean_object* v___x_4236_; 
if (v_isShared_4234_ == 0)
{
v___x_4236_ = v___x_4233_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v_a_4231_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
return v___x_4236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_canContribute_4239_ = _args[0];
lean_object* v_empty_4240_ = _args[1];
lean_object* v_isEmpty_4241_ = _args[2];
lean_object* v_atom_4242_ = _args[3];
lean_object* v_and_4243_ = _args[4];
lean_object* v_or_4244_ = _args[5];
lean_object* v_e_4245_ = _args[6];
lean_object* v_admitConjunct_4246_ = _args[7];
lean_object* v___y_4247_ = _args[8];
lean_object* v___y_4248_ = _args[9];
lean_object* v___y_4249_ = _args[10];
lean_object* v___y_4250_ = _args[11];
lean_object* v___y_4251_ = _args[12];
lean_object* v___y_4252_ = _args[13];
lean_object* v___y_4253_ = _args[14];
lean_object* v___y_4254_ = _args[15];
lean_object* v___y_4255_ = _args[16];
lean_object* v___y_4256_ = _args[17];
lean_object* v___y_4257_ = _args[18];
lean_object* v___y_4258_ = _args[19];
lean_object* v___y_4259_ = _args[20];
_start:
{
lean_object* v_res_4260_; 
v_res_4260_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4239_, v_empty_4240_, v_isEmpty_4241_, v_atom_4242_, v_and_4243_, v_or_4244_, v_e_4245_, v_admitConjunct_4246_, v___y_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
lean_dec(v___y_4258_);
lean_dec_ref(v___y_4257_);
lean_dec(v___y_4256_);
lean_dec_ref(v___y_4255_);
lean_dec(v___y_4254_);
lean_dec_ref(v___y_4253_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec(v___y_4249_);
lean_dec(v___y_4248_);
lean_dec(v___y_4247_);
return v_res_4260_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(lean_object* v_a_4261_, lean_object* v_v_4262_, lean_object* v_sub_4263_){
_start:
{
lean_object* v___x_4264_; 
v___x_4264_ = l_Lean_Meta_Grind_Formula_Summary_find_x3f___redArg(v_a_4261_, v_sub_4263_);
if (!lean_is_scalar(v___x_4264_))
{
lean_object* v_val_4266_; lean_object* v_lin_4267_; lean_object* v_k_4268_; lean_object* v___x_4269_; 
v_val_4266_ = lean_ctor_get(v___x_4264_, 0);
lean_inc(v_val_4266_);
lean_dec_ref_known(v___x_4264_, 1);
v_lin_4267_ = lean_ctor_get(v_v_4262_, 0);
v_k_4268_ = lean_ctor_get(v_v_4262_, 1);
v___x_4269_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_val_4266_, v_lin_4267_);
if (!lean_is_scalar(v___x_4269_))
{
lean_object* v_val_4271_; lean_object* v___x_4273_; uint8_t v_isShared_4274_; uint8_t v_isSharedCheck_4283_; 
v_val_4271_ = lean_ctor_get(v___x_4269_, 0);
v_isSharedCheck_4283_ = !lean_is_exclusive(v___x_4269_);
if (v_isSharedCheck_4283_ == 0)
{
v___x_4273_ = v___x_4269_;
v_isShared_4274_ = v_isSharedCheck_4283_;
goto v_resetjp_4272_;
}
else
{
lean_inc(v_val_4271_);
lean_dec(v___x_4269_);
v___x_4273_ = lean_box(0);
v_isShared_4274_ = v_isSharedCheck_4283_;
goto v_resetjp_4272_;
}
v_resetjp_4272_:
{
lean_object* v_snd_4275_; lean_object* v_k_4276_; lean_object* v_atom_4277_; uint8_t v___x_4278_; 
v_snd_4275_ = lean_ctor_get(v_val_4271_, 1);
lean_inc(v_snd_4275_);
lean_dec(v_val_4271_);
v_k_4276_ = lean_ctor_get(v_snd_4275_, 1);
lean_inc(v_k_4276_);
v_atom_4277_ = lean_ctor_get(v_snd_4275_, 2);
lean_inc_ref(v_atom_4277_);
lean_dec(v_snd_4275_);
v___x_4278_ = lean_int_dec_le(v_k_4268_, v_k_4276_);
lean_dec(v_k_4276_);
if (v___x_4278_ == 0)
{
lean_object* v___x_4279_; 
lean_dec_ref(v_atom_4277_);
lean_del_object(v___x_4273_);
v___x_4279_ = lean_box(0);
return v___x_4279_;
}
else
{
lean_object* v___x_4281_; 
if (v_isShared_4274_ == 0)
{
lean_ctor_set(v___x_4273_, 0, v_atom_4277_);
v___x_4281_ = v___x_4273_;
goto v_reusejp_4280_;
}
else
{
lean_object* v_reuseFailAlloc_4282_; 
v_reuseFailAlloc_4282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4282_, 0, v_atom_4277_);
v___x_4281_ = v_reuseFailAlloc_4282_;
goto v_reusejp_4280_;
}
v_reusejp_4280_:
{
return v___x_4281_;
}
}
}
}
else
{
lean_object* v___x_4270_; 
v___x_4270_ = lean_box(0);
return v___x_4270_;
}
}
else
{
lean_object* v___x_4265_; 
v___x_4265_ = lean_box(0);
return v___x_4265_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed(lean_object* v_a_4284_, lean_object* v_v_4285_, lean_object* v_sub_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(v_a_4284_, v_v_4285_, v_sub_4286_);
lean_dec_ref(v_sub_4286_);
lean_dec_ref(v_v_4285_);
lean_dec_ref(v_a_4284_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(lean_object* v_a_4296_, lean_object* v_e_4297_, lean_object* v_init_4298_, lean_object* v_x_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_){
_start:
{
lean_object* v_d_4312_; 
if (!lean_is_scalar(v_x_4299_))
{
lean_object* v_v_4315_; lean_object* v_l_4316_; lean_object* v_r_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___f_4320_; lean_object* v___x_4321_; 
v_v_4315_ = lean_ctor_get(v_x_4299_, 2);
lean_inc_n(v_v_4315_, 2);
v_l_4316_ = lean_ctor_get(v_x_4299_, 3);
lean_inc(v_l_4316_);
v_r_4317_ = lean_ctor_get(v_x_4299_, 4);
lean_inc(v_r_4317_);
lean_dec_ref_known(v_x_4299_, 5);
v___x_4318_ = lean_box(0);
v___x_4319_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
lean_inc_ref_n(v_a_4296_, 2);
v___f_4320_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4320_, 0, v_a_4296_);
lean_closure_set(v___f_4320_, 1, v_v_4315_);
lean_inc_ref(v_e_4297_);
v___x_4321_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4296_, v_e_4297_, v_init_4298_, v_l_4316_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_, v___y_4307_, v___y_4308_, v___y_4309_);
if (lean_ptr_tag(v___x_4321_) == 0)
{
lean_object* v_a_4322_; 
v_a_4322_ = lean_ctor_get(v___x_4321_, 0);
lean_inc(v_a_4322_);
lean_dec_ref_known(v___x_4321_, 1);
if (lean_obj_tag(v_a_4322_) == 0)
{
lean_object* v_a_4323_; 
lean_dec_ref(v___f_4320_);
lean_dec(v_r_4317_);
lean_dec(v_v_4315_);
lean_dec_ref(v_e_4297_);
lean_dec_ref(v_a_4296_);
v_a_4323_ = lean_ctor_get(v_a_4322_, 0);
lean_inc(v_a_4323_);
lean_dec_ref_known(v_a_4322_, 1);
v_d_4312_ = v_a_4323_;
goto v___jp_4311_;
}
else
{
lean_object* v_lin_4324_; lean_object* v_k_4325_; lean_object* v___x_4327_; uint8_t v_isShared_4328_; uint8_t v_isSharedCheck_4356_; 
lean_dec_ref_known(v_a_4322_, 1);
v_lin_4324_ = lean_ctor_get(v_v_4315_, 0);
v_k_4325_ = lean_ctor_get(v_v_4315_, 1);
v_isSharedCheck_4356_ = !lean_is_exclusive(v_v_4315_);
if (v_isSharedCheck_4356_ == 0)
{
lean_object* v_unused_4357_; 
v_unused_4357_ = lean_ctor_get(v_v_4315_, 2);
lean_dec(v_unused_4357_);
v___x_4327_ = v_v_4315_;
v_isShared_4328_ = v_isSharedCheck_4356_;
goto v_resetjp_4326_;
}
else
{
lean_inc(v_k_4325_);
lean_inc(v_lin_4324_);
lean_dec(v_v_4315_);
v___x_4327_ = lean_box(0);
v_isShared_4328_ = v_isSharedCheck_4356_;
goto v_resetjp_4326_;
}
v_resetjp_4326_:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4332_; 
v___x_4329_ = l_Int_Internal_Linear_Poly_addConst(v_lin_4324_, v_k_4325_);
lean_dec(v_k_4325_);
lean_inc_ref(v_e_4297_);
v___x_4330_ = lean_alloc_ctor(17, 2, 0);
lean_ctor_set(v___x_4330_, 0, v_e_4297_);
lean_ctor_set(v___x_4330_, 1, v___f_4320_);
if (v_isShared_4328_ == 0)
{
lean_ctor_set(v___x_4327_, 2, v___x_4318_);
lean_ctor_set(v___x_4327_, 1, v___x_4330_);
lean_ctor_set(v___x_4327_, 0, v___x_4329_);
v___x_4332_ = v___x_4327_;
goto v_reusejp_4331_;
}
else
{
lean_object* v_reuseFailAlloc_4355_; 
v_reuseFailAlloc_4355_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4355_, 0, v___x_4329_);
lean_ctor_set(v_reuseFailAlloc_4355_, 1, v___x_4330_);
lean_ctor_set(v_reuseFailAlloc_4355_, 2, v___x_4318_);
v___x_4332_ = v_reuseFailAlloc_4355_;
goto v_reusejp_4331_;
}
v_reusejp_4331_:
{
lean_object* v___x_4333_; 
v___x_4333_ = lean_grind_cutsat_assert_le(v___x_4332_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_, v___y_4307_, v___y_4308_, v___y_4309_);
if (lean_ptr_tag(v___x_4333_) == 0)
{
lean_object* v___x_4334_; 
lean_dec_ref_known(v___x_4333_, 1);
v___x_4334_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v___y_4300_, v___y_4308_);
if (lean_ptr_tag(v___x_4334_) == 0)
{
lean_object* v_a_4335_; uint8_t v___x_4336_; 
v_a_4335_ = lean_ctor_get(v___x_4334_, 0);
lean_inc(v_a_4335_);
lean_dec_ref_known(v___x_4334_, 1);
v___x_4336_ = lean_unbox(v_a_4335_);
lean_dec(v_a_4335_);
if (v___x_4336_ == 0)
{
v_init_4298_ = v___x_4319_;
v_x_4299_ = v_r_4317_;
goto _start;
}
else
{
lean_object* v___x_4338_; 
lean_dec(v_r_4317_);
lean_dec_ref(v_e_4297_);
lean_dec_ref(v_a_4296_);
v___x_4338_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2));
v_d_4312_ = v___x_4338_;
goto v___jp_4311_;
}
}
else
{
lean_object* v_a_4339_; lean_object* v___x_4341_; uint8_t v_isShared_4342_; uint8_t v_isSharedCheck_4346_; 
lean_dec(v_r_4317_);
lean_dec_ref(v_e_4297_);
lean_dec_ref(v_a_4296_);
v_a_4339_ = lean_ctor_get(v___x_4334_, 0);
v_isSharedCheck_4346_ = !lean_is_exclusive(v___x_4334_);
if (v_isSharedCheck_4346_ == 0)
{
v___x_4341_ = v___x_4334_;
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
else
{
lean_inc(v_a_4339_);
lean_dec(v___x_4334_);
v___x_4341_ = lean_box(0);
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
v_resetjp_4340_:
{
lean_object* v___x_4344_; 
if (v_isShared_4342_ == 0)
{
v___x_4344_ = v___x_4341_;
goto v_reusejp_4343_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v_a_4339_);
v___x_4344_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4343_;
}
v_reusejp_4343_:
{
return v___x_4344_;
}
}
}
}
else
{
lean_object* v_a_4347_; lean_object* v___x_4349_; uint8_t v_isShared_4350_; uint8_t v_isSharedCheck_4354_; 
lean_dec(v_r_4317_);
lean_dec_ref(v_e_4297_);
lean_dec_ref(v_a_4296_);
v_a_4347_ = lean_ctor_get(v___x_4333_, 0);
v_isSharedCheck_4354_ = !lean_is_exclusive(v___x_4333_);
if (v_isSharedCheck_4354_ == 0)
{
v___x_4349_ = v___x_4333_;
v_isShared_4350_ = v_isSharedCheck_4354_;
goto v_resetjp_4348_;
}
else
{
lean_inc(v_a_4347_);
lean_dec(v___x_4333_);
v___x_4349_ = lean_box(0);
v_isShared_4350_ = v_isSharedCheck_4354_;
goto v_resetjp_4348_;
}
v_resetjp_4348_:
{
lean_object* v___x_4352_; 
if (v_isShared_4350_ == 0)
{
v___x_4352_ = v___x_4349_;
goto v_reusejp_4351_;
}
else
{
lean_object* v_reuseFailAlloc_4353_; 
v_reuseFailAlloc_4353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4353_, 0, v_a_4347_);
v___x_4352_ = v_reuseFailAlloc_4353_;
goto v_reusejp_4351_;
}
v_reusejp_4351_:
{
return v___x_4352_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___f_4320_);
lean_dec(v_r_4317_);
lean_dec(v_v_4315_);
lean_dec_ref(v_e_4297_);
lean_dec_ref(v_a_4296_);
return v___x_4321_;
}
}
else
{
lean_object* v___x_4358_; lean_object* v___x_4359_; 
lean_dec_ref(v_e_4297_);
lean_dec_ref(v_a_4296_);
v___x_4358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4358_, 0, v_init_4298_);
v___x_4359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4359_, 0, v___x_4358_);
return v___x_4359_;
}
v___jp_4311_:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; 
v___x_4313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4313_, 0, v_d_4312_);
v___x_4314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4313_);
return v___x_4314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___boxed(lean_object* v_a_4360_, lean_object* v_e_4361_, lean_object* v_init_4362_, lean_object* v_x_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_){
_start:
{
lean_object* v_res_4375_; 
v_res_4375_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4360_, v_e_4361_, v_init_4362_, v_x_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_);
lean_dec(v___y_4373_);
lean_dec_ref(v___y_4372_);
lean_dec(v___y_4371_);
lean_dec_ref(v___y_4370_);
lean_dec(v___y_4369_);
lean_dec_ref(v___y_4368_);
lean_dec(v___y_4367_);
lean_dec_ref(v___y_4366_);
lean_dec(v___y_4365_);
lean_dec(v___y_4364_);
return v_res_4375_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4(void){
_start:
{
lean_object* v___x_4380_; lean_object* v___x_4381_; 
v___x_4380_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4381_, 0, v___x_4380_);
lean_ctor_set(v___x_4381_, 1, v___x_4380_);
return v___x_4381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(lean_object* v_e_4382_, lean_object* v_a_4383_, lean_object* v_a_4384_, lean_object* v_a_4385_, lean_object* v_a_4386_, lean_object* v_a_4387_, lean_object* v_a_4388_, lean_object* v_a_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_){
_start:
{
lean_object* v___x_4394_; 
v___x_4394_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_4385_);
if (lean_ptr_tag(v___x_4394_) == 0)
{
lean_object* v_a_4395_; lean_object* v___x_4397_; uint8_t v_isShared_4398_; uint8_t v_isSharedCheck_4501_; 
v_a_4395_ = lean_ctor_get(v___x_4394_, 0);
v_isSharedCheck_4501_ = !lean_is_exclusive(v___x_4394_);
if (v_isSharedCheck_4501_ == 0)
{
v___x_4397_ = v___x_4394_;
v_isShared_4398_ = v_isSharedCheck_4501_;
goto v_resetjp_4396_;
}
else
{
lean_inc(v_a_4395_);
lean_dec(v___x_4394_);
v___x_4397_ = lean_box(0);
v_isShared_4398_ = v_isSharedCheck_4501_;
goto v_resetjp_4396_;
}
v_resetjp_4396_:
{
uint8_t v_lia_4399_; 
v_lia_4399_ = lean_ctor_get_uint8(v_a_4395_, sizeof(void*)*19 + 25);
lean_dec(v_a_4395_);
if (v_lia_4399_ == 0)
{
lean_object* v___x_4400_; lean_object* v___x_4402_; 
lean_dec_ref(v_e_4382_);
v___x_4400_ = lean_box(0);
if (v_isShared_4398_ == 0)
{
lean_ctor_set(v___x_4397_, 0, v___x_4400_);
v___x_4402_ = v___x_4397_;
goto v_reusejp_4401_;
}
else
{
lean_object* v_reuseFailAlloc_4403_; 
v_reuseFailAlloc_4403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4403_, 0, v___x_4400_);
v___x_4402_ = v_reuseFailAlloc_4403_;
goto v_reusejp_4401_;
}
v_reusejp_4401_:
{
return v___x_4402_;
}
}
else
{
lean_object* v___x_4404_; 
lean_del_object(v___x_4397_);
v___x_4404_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_4383_, v_a_4391_);
if (lean_ptr_tag(v___x_4404_) == 0)
{
lean_object* v_a_4405_; lean_object* v___x_4407_; uint8_t v_isShared_4408_; uint8_t v_isSharedCheck_4492_; 
v_a_4405_ = lean_ctor_get(v___x_4404_, 0);
v_isSharedCheck_4492_ = !lean_is_exclusive(v___x_4404_);
if (v_isSharedCheck_4492_ == 0)
{
v___x_4407_ = v___x_4404_;
v_isShared_4408_ = v_isSharedCheck_4492_;
goto v_resetjp_4406_;
}
else
{
lean_inc(v_a_4405_);
lean_dec(v___x_4404_);
v___x_4407_ = lean_box(0);
v_isShared_4408_ = v_isSharedCheck_4492_;
goto v_resetjp_4406_;
}
v_resetjp_4406_:
{
uint8_t v___x_4409_; 
v___x_4409_ = lean_unbox(v_a_4405_);
if (v___x_4409_ == 0)
{
lean_object* v___x_4410_; lean_object* v___f_4411_; lean_object* v___x_4412_; 
lean_del_object(v___x_4407_);
v___x_4410_ = lean_box(v_lia_4399_);
v___f_4411_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4411_, 0, v_a_4405_);
lean_closure_set(v___f_4411_, 1, v___x_4410_);
v___x_4412_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_4382_, v_a_4383_);
if (lean_ptr_tag(v___x_4412_) == 0)
{
lean_object* v_a_4413_; lean_object* v___f_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; 
v_a_4413_ = lean_ctor_get(v___x_4412_, 0);
lean_inc(v_a_4413_);
lean_dec_ref_known(v___x_4412_, 1);
v___f_4414_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed), 15, 1);
lean_closure_set(v___f_4414_, 0, v_a_4413_);
v___x_4415_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0));
v___x_4416_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_4417_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1));
v___x_4418_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2));
v___x_4419_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3));
v___x_4420_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4421_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4);
v___x_4422_ = lean_st_mk_ref(v___x_4421_);
v___x_4423_ = lean_st_mk_ref(v___x_4420_);
lean_inc_ref(v_e_4382_);
v___x_4424_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v___x_4415_, v___x_4416_, v___f_4411_, v___f_4414_, v___x_4417_, v___x_4418_, v_e_4382_, v___x_4419_, v___x_4423_, v___x_4422_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v_a_4387_, v_a_4388_, v_a_4389_, v_a_4390_, v_a_4391_, v_a_4392_);
if (lean_ptr_tag(v___x_4424_) == 0)
{
lean_object* v_a_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; 
v_a_4425_ = lean_ctor_get(v___x_4424_, 0);
lean_inc(v_a_4425_);
lean_dec_ref_known(v___x_4424_, 1);
v___x_4426_ = lean_st_ref_get(v___x_4423_);
lean_dec(v___x_4423_);
lean_dec(v___x_4426_);
v___x_4427_ = lean_st_ref_get(v___x_4422_);
lean_dec(v___x_4422_);
lean_dec(v___x_4427_);
v___x_4428_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_4383_, v_a_4391_);
if (lean_ptr_tag(v___x_4428_) == 0)
{
lean_object* v_a_4429_; lean_object* v___x_4431_; uint8_t v_isShared_4432_; uint8_t v_isSharedCheck_4463_; 
v_a_4429_ = lean_ctor_get(v___x_4428_, 0);
v_isSharedCheck_4463_ = !lean_is_exclusive(v___x_4428_);
if (v_isSharedCheck_4463_ == 0)
{
v___x_4431_ = v___x_4428_;
v_isShared_4432_ = v_isSharedCheck_4463_;
goto v_resetjp_4430_;
}
else
{
lean_inc(v_a_4429_);
lean_dec(v___x_4428_);
v___x_4431_ = lean_box(0);
v_isShared_4432_ = v_isSharedCheck_4463_;
goto v_resetjp_4430_;
}
v_resetjp_4430_:
{
uint8_t v___x_4433_; 
v___x_4433_ = lean_unbox(v_a_4429_);
lean_dec(v_a_4429_);
if (v___x_4433_ == 0)
{
lean_object* v_root_4434_; lean_object* v_ordered_4435_; lean_object* v___x_4436_; lean_object* v_a_4438_; lean_object* v___x_4447_; lean_object* v___x_4448_; 
v_root_4434_ = lean_ctor_get(v_a_4425_, 0);
v_ordered_4435_ = lean_ctor_get(v_root_4434_, 0);
lean_inc(v_ordered_4435_);
v___x_4436_ = lean_box(0);
v___x_4447_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
v___x_4448_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4425_, v_e_4382_, v___x_4447_, v_ordered_4435_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v_a_4387_, v_a_4388_, v_a_4389_, v_a_4390_, v_a_4391_, v_a_4392_);
if (lean_ptr_tag(v___x_4448_) == 0)
{
lean_object* v_a_4449_; lean_object* v_a_4450_; 
v_a_4449_ = lean_ctor_get(v___x_4448_, 0);
lean_inc(v_a_4449_);
lean_dec_ref_known(v___x_4448_, 1);
v_a_4450_ = lean_ctor_get(v_a_4449_, 0);
lean_inc(v_a_4450_);
lean_dec(v_a_4449_);
v_a_4438_ = v_a_4450_;
goto v___jp_4437_;
}
else
{
lean_object* v_a_4451_; lean_object* v___x_4453_; uint8_t v_isShared_4454_; uint8_t v_isSharedCheck_4458_; 
lean_del_object(v___x_4431_);
v_a_4451_ = lean_ctor_get(v___x_4448_, 0);
v_isSharedCheck_4458_ = !lean_is_exclusive(v___x_4448_);
if (v_isSharedCheck_4458_ == 0)
{
v___x_4453_ = v___x_4448_;
v_isShared_4454_ = v_isSharedCheck_4458_;
goto v_resetjp_4452_;
}
else
{
lean_inc(v_a_4451_);
lean_dec(v___x_4448_);
v___x_4453_ = lean_box(0);
v_isShared_4454_ = v_isSharedCheck_4458_;
goto v_resetjp_4452_;
}
v_resetjp_4452_:
{
lean_object* v___x_4456_; 
if (v_isShared_4454_ == 0)
{
v___x_4456_ = v___x_4453_;
goto v_reusejp_4455_;
}
else
{
lean_object* v_reuseFailAlloc_4457_; 
v_reuseFailAlloc_4457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4457_, 0, v_a_4451_);
v___x_4456_ = v_reuseFailAlloc_4457_;
goto v_reusejp_4455_;
}
v_reusejp_4455_:
{
return v___x_4456_;
}
}
}
v___jp_4437_:
{
lean_object* v_fst_4439_; 
v_fst_4439_ = lean_ctor_get(v_a_4438_, 0);
lean_inc(v_fst_4439_);
lean_dec_ref(v_a_4438_);
if (!lean_is_scalar(v_fst_4439_))
{
lean_object* v_val_4443_; lean_object* v___x_4445_; 
v_val_4443_ = lean_ctor_get(v_fst_4439_, 0);
lean_inc(v_val_4443_);
lean_dec_ref_known(v_fst_4439_, 1);
if (v_isShared_4432_ == 0)
{
lean_ctor_set(v___x_4431_, 0, v_val_4443_);
v___x_4445_ = v___x_4431_;
goto v_reusejp_4444_;
}
else
{
lean_object* v_reuseFailAlloc_4446_; 
v_reuseFailAlloc_4446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4446_, 0, v_val_4443_);
v___x_4445_ = v_reuseFailAlloc_4446_;
goto v_reusejp_4444_;
}
v_reusejp_4444_:
{
return v___x_4445_;
}
}
else
{
lean_object* v___x_4441_; 
if (v_isShared_4432_ == 0)
{
lean_ctor_set(v___x_4431_, 0, v___x_4436_);
v___x_4441_ = v___x_4431_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4442_; 
v_reuseFailAlloc_4442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4442_, 0, v___x_4436_);
v___x_4441_ = v_reuseFailAlloc_4442_;
goto v_reusejp_4440_;
}
v_reusejp_4440_:
{
return v___x_4441_;
}
}
}
}
else
{
lean_object* v___x_4459_; lean_object* v___x_4461_; 
lean_dec(v_a_4425_);
lean_dec_ref(v_e_4382_);
v___x_4459_ = lean_box(0);
if (v_isShared_4432_ == 0)
{
lean_ctor_set(v___x_4431_, 0, v___x_4459_);
v___x_4461_ = v___x_4431_;
goto v_reusejp_4460_;
}
else
{
lean_object* v_reuseFailAlloc_4462_; 
v_reuseFailAlloc_4462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4462_, 0, v___x_4459_);
v___x_4461_ = v_reuseFailAlloc_4462_;
goto v_reusejp_4460_;
}
v_reusejp_4460_:
{
return v___x_4461_;
}
}
}
}
else
{
lean_object* v_a_4464_; lean_object* v___x_4466_; uint8_t v_isShared_4467_; uint8_t v_isSharedCheck_4471_; 
lean_dec(v_a_4425_);
lean_dec_ref(v_e_4382_);
v_a_4464_ = lean_ctor_get(v___x_4428_, 0);
v_isSharedCheck_4471_ = !lean_is_exclusive(v___x_4428_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4466_ = v___x_4428_;
v_isShared_4467_ = v_isSharedCheck_4471_;
goto v_resetjp_4465_;
}
else
{
lean_inc(v_a_4464_);
lean_dec(v___x_4428_);
v___x_4466_ = lean_box(0);
v_isShared_4467_ = v_isSharedCheck_4471_;
goto v_resetjp_4465_;
}
v_resetjp_4465_:
{
lean_object* v___x_4469_; 
if (v_isShared_4467_ == 0)
{
v___x_4469_ = v___x_4466_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v_a_4464_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
return v___x_4469_;
}
}
}
}
else
{
lean_object* v_a_4472_; lean_object* v___x_4474_; uint8_t v_isShared_4475_; uint8_t v_isSharedCheck_4479_; 
lean_dec(v___x_4423_);
lean_dec(v___x_4422_);
lean_dec_ref(v_e_4382_);
v_a_4472_ = lean_ctor_get(v___x_4424_, 0);
v_isSharedCheck_4479_ = !lean_is_exclusive(v___x_4424_);
if (v_isSharedCheck_4479_ == 0)
{
v___x_4474_ = v___x_4424_;
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
else
{
lean_inc(v_a_4472_);
lean_dec(v___x_4424_);
v___x_4474_ = lean_box(0);
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
v_resetjp_4473_:
{
lean_object* v___x_4477_; 
if (v_isShared_4475_ == 0)
{
v___x_4477_ = v___x_4474_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4478_; 
v_reuseFailAlloc_4478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4478_, 0, v_a_4472_);
v___x_4477_ = v_reuseFailAlloc_4478_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
return v___x_4477_;
}
}
}
}
else
{
lean_object* v_a_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4487_; 
lean_dec_ref(v___f_4411_);
lean_dec_ref(v_e_4382_);
v_a_4480_ = lean_ctor_get(v___x_4412_, 0);
v_isSharedCheck_4487_ = !lean_is_exclusive(v___x_4412_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4482_ = v___x_4412_;
v_isShared_4483_ = v_isSharedCheck_4487_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_a_4480_);
lean_dec(v___x_4412_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4487_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v___x_4485_; 
if (v_isShared_4483_ == 0)
{
v___x_4485_ = v___x_4482_;
goto v_reusejp_4484_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v_a_4480_);
v___x_4485_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4484_;
}
v_reusejp_4484_:
{
return v___x_4485_;
}
}
}
}
else
{
lean_object* v___x_4488_; lean_object* v___x_4490_; 
lean_dec(v_a_4405_);
lean_dec_ref(v_e_4382_);
v___x_4488_ = lean_box(0);
if (v_isShared_4408_ == 0)
{
lean_ctor_set(v___x_4407_, 0, v___x_4488_);
v___x_4490_ = v___x_4407_;
goto v_reusejp_4489_;
}
else
{
lean_object* v_reuseFailAlloc_4491_; 
v_reuseFailAlloc_4491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4491_, 0, v___x_4488_);
v___x_4490_ = v_reuseFailAlloc_4491_;
goto v_reusejp_4489_;
}
v_reusejp_4489_:
{
return v___x_4490_;
}
}
}
}
else
{
lean_object* v_a_4493_; lean_object* v___x_4495_; uint8_t v_isShared_4496_; uint8_t v_isSharedCheck_4500_; 
lean_dec_ref(v_e_4382_);
v_a_4493_ = lean_ctor_get(v___x_4404_, 0);
v_isSharedCheck_4500_ = !lean_is_exclusive(v___x_4404_);
if (v_isSharedCheck_4500_ == 0)
{
v___x_4495_ = v___x_4404_;
v_isShared_4496_ = v_isSharedCheck_4500_;
goto v_resetjp_4494_;
}
else
{
lean_inc(v_a_4493_);
lean_dec(v___x_4404_);
v___x_4495_ = lean_box(0);
v_isShared_4496_ = v_isSharedCheck_4500_;
goto v_resetjp_4494_;
}
v_resetjp_4494_:
{
lean_object* v___x_4498_; 
if (v_isShared_4496_ == 0)
{
v___x_4498_ = v___x_4495_;
goto v_reusejp_4497_;
}
else
{
lean_object* v_reuseFailAlloc_4499_; 
v_reuseFailAlloc_4499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4499_, 0, v_a_4493_);
v___x_4498_ = v_reuseFailAlloc_4499_;
goto v_reusejp_4497_;
}
v_reusejp_4497_:
{
return v___x_4498_;
}
}
}
}
}
}
else
{
lean_object* v_a_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4509_; 
lean_dec_ref(v_e_4382_);
v_a_4502_ = lean_ctor_get(v___x_4394_, 0);
v_isSharedCheck_4509_ = !lean_is_exclusive(v___x_4394_);
if (v_isSharedCheck_4509_ == 0)
{
v___x_4504_ = v___x_4394_;
v_isShared_4505_ = v_isSharedCheck_4509_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_a_4502_);
lean_dec(v___x_4394_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4509_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4507_; 
if (v_isShared_4505_ == 0)
{
v___x_4507_ = v___x_4504_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4508_; 
v_reuseFailAlloc_4508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4508_, 0, v_a_4502_);
v___x_4507_ = v_reuseFailAlloc_4508_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
return v___x_4507_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___boxed(lean_object* v_e_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_, lean_object* v_a_4513_, lean_object* v_a_4514_, lean_object* v_a_4515_, lean_object* v_a_4516_, lean_object* v_a_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_){
_start:
{
lean_object* v_res_4522_; 
v_res_4522_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(v_e_4510_, v_a_4511_, v_a_4512_, v_a_4513_, v_a_4514_, v_a_4515_, v_a_4516_, v_a_4517_, v_a_4518_, v_a_4519_, v_a_4520_);
lean_dec(v_a_4520_);
lean_dec_ref(v_a_4519_);
lean_dec(v_a_4518_);
lean_dec_ref(v_a_4517_);
lean_dec(v_a_4516_);
lean_dec_ref(v_a_4515_);
lean_dec(v_a_4514_);
lean_dec_ref(v_a_4513_);
lean_dec(v_a_4512_);
lean_dec(v_a_4511_);
return v_res_4522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(lean_object* v_00_u03c3_4523_, lean_object* v_x_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_){
_start:
{
lean_object* v___x_4538_; 
v___x_4538_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_);
return v___x_4538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___boxed(lean_object* v_00_u03c3_4539_, lean_object* v_x_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_){
_start:
{
lean_object* v_res_4554_; 
v_res_4554_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(v_00_u03c3_4539_, v_x_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_, v___y_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_);
lean_dec(v___y_4552_);
lean_dec_ref(v___y_4551_);
lean_dec(v___y_4550_);
lean_dec_ref(v___y_4549_);
lean_dec(v___y_4548_);
lean_dec_ref(v___y_4547_);
lean_dec(v___y_4546_);
lean_dec_ref(v___y_4545_);
lean_dec(v___y_4544_);
lean_dec(v___y_4543_);
lean_dec(v___y_4542_);
lean_dec(v___y_4541_);
return v_res_4554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(lean_object* v_00_u03c3_4555_, lean_object* v_canContribute_4556_, lean_object* v_empty_4557_, lean_object* v_isEmpty_4558_, lean_object* v_atom_4559_, lean_object* v_and_4560_, lean_object* v_or_4561_, lean_object* v_e_4562_, lean_object* v_admitConjunct_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_){
_start:
{
lean_object* v___x_4577_; 
v___x_4577_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4556_, v_empty_4557_, v_isEmpty_4558_, v_atom_4559_, v_and_4560_, v_or_4561_, v_e_4562_, v_admitConjunct_4563_, v___y_4564_, v___y_4565_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_);
return v___x_4577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_4578_ = _args[0];
lean_object* v_canContribute_4579_ = _args[1];
lean_object* v_empty_4580_ = _args[2];
lean_object* v_isEmpty_4581_ = _args[3];
lean_object* v_atom_4582_ = _args[4];
lean_object* v_and_4583_ = _args[5];
lean_object* v_or_4584_ = _args[6];
lean_object* v_e_4585_ = _args[7];
lean_object* v_admitConjunct_4586_ = _args[8];
lean_object* v___y_4587_ = _args[9];
lean_object* v___y_4588_ = _args[10];
lean_object* v___y_4589_ = _args[11];
lean_object* v___y_4590_ = _args[12];
lean_object* v___y_4591_ = _args[13];
lean_object* v___y_4592_ = _args[14];
lean_object* v___y_4593_ = _args[15];
lean_object* v___y_4594_ = _args[16];
lean_object* v___y_4595_ = _args[17];
lean_object* v___y_4596_ = _args[18];
lean_object* v___y_4597_ = _args[19];
lean_object* v___y_4598_ = _args[20];
lean_object* v___y_4599_ = _args[21];
_start:
{
lean_object* v_res_4600_; 
v_res_4600_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(v_00_u03c3_4578_, v_canContribute_4579_, v_empty_4580_, v_isEmpty_4581_, v_atom_4582_, v_and_4583_, v_or_4584_, v_e_4585_, v_admitConjunct_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
lean_dec(v___y_4598_);
lean_dec_ref(v___y_4597_);
lean_dec(v___y_4596_);
lean_dec_ref(v___y_4595_);
lean_dec(v___y_4594_);
lean_dec_ref(v___y_4593_);
lean_dec(v___y_4592_);
lean_dec_ref(v___y_4591_);
lean_dec(v___y_4590_);
lean_dec(v___y_4589_);
lean_dec(v___y_4588_);
lean_dec(v___y_4587_);
return v_res_4600_;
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
