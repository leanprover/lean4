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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
case 2:
{
lean_object* v___x_385_; 
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v_x_339_);
lean_ctor_set(v___x_385_, 1, v_x_340_);
v___y_355_ = v___x_385_;
goto v___jp_354_;
}
default: LEAN_UNREACHABLE();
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_535_, lean_object* v_vals_536_, lean_object* v_k_537_, lean_object* v_miss_538_, size_t v_i_539_){
_start:
{
size_t v___x_540_; uint8_t v___x_541_; 
v___x_540_ = lean_array_size(v_keys_535_);
v___x_541_ = lean_usize_dec_lt(v_i_539_, v___x_540_);
if (v___x_541_ == 0)
{
lean_inc(v_miss_538_);
return v_miss_538_;
}
else
{
lean_object* v_key_542_; uint8_t v___x_543_; 
v_key_542_ = lean_array_uget_borrowed(v_keys_535_, v_i_539_);
v___x_543_ = l_Int_Internal_Linear_instBEqPoly_beq(v_k_537_, v_key_542_);
if (v___x_543_ == 0)
{
size_t v___x_544_; size_t v___x_545_; 
v___x_544_ = ((size_t)1ULL);
v___x_545_ = lean_usize_add(v_i_539_, v___x_544_);
v_i_539_ = v___x_545_;
goto _start;
}
else
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_array_uget_borrowed(v_vals_536_, v_i_539_);
lean_inc(v___x_547_);
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
return v___x_548_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_549_, lean_object* v_vals_550_, lean_object* v_k_551_, lean_object* v_miss_552_, lean_object* v_i_553_){
_start:
{
size_t v_i_boxed_554_; lean_object* v_res_555_; 
v_i_boxed_554_ = lean_unbox_usize(v_i_553_);
lean_dec(v_i_553_);
v_res_555_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_549_, v_vals_550_, v_k_551_, v_miss_552_, v_i_boxed_554_);
lean_dec(v_miss_552_);
lean_dec_ref(v_k_551_);
lean_dec_ref(v_vals_550_);
lean_dec_ref(v_keys_549_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_556_, size_t v_x_557_, lean_object* v_x_558_){
_start:
{
if (lean_ptr_tag(v_x_556_) == 0)
{
lean_object* v_es_559_; lean_object* v___x_560_; size_t v___x_561_; size_t v___x_562_; lean_object* v_j_563_; lean_object* v___x_564_; 
v_es_559_ = lean_ctor_get(v_x_556_, 0);
v___x_560_ = lean_box(2);
v___x_561_ = ((size_t)31ULL);
v___x_562_ = lean_usize_land(v_x_557_, v___x_561_);
v_j_563_ = lean_usize_to_nat(v___x_562_);
v___x_564_ = lean_array_get_borrowed(v___x_560_, v_es_559_, v_j_563_);
lean_dec(v_j_563_);
switch(lean_obj_tag(v___x_564_))
{
case 0:
{
lean_object* v_key_565_; lean_object* v_val_566_; uint8_t v___x_567_; 
v_key_565_ = lean_ctor_get(v___x_564_, 0);
v_val_566_ = lean_ctor_get(v___x_564_, 1);
v___x_567_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_558_, v_key_565_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; 
v___x_568_ = lean_box(0);
return v___x_568_;
}
else
{
lean_object* v___x_569_; 
lean_inc(v_val_566_);
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v_val_566_);
return v___x_569_;
}
}
case 1:
{
lean_object* v_node_570_; size_t v___x_571_; size_t v___x_572_; 
v_node_570_ = lean_ctor_get(v___x_564_, 0);
v___x_571_ = ((size_t)5ULL);
v___x_572_ = lean_usize_shift_right(v_x_557_, v___x_571_);
v_x_556_ = v_node_570_;
v_x_557_ = v___x_572_;
goto _start;
}
case 2:
{
lean_object* v___x_574_; 
v___x_574_ = lean_box(0);
return v___x_574_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_575_; lean_object* v_vs_576_; lean_object* v___x_577_; size_t v_i_578_; lean_object* v___x_579_; 
v_ks_575_ = lean_ctor_get(v_x_556_, 0);
v_vs_576_ = lean_ctor_get(v_x_556_, 1);
v___x_577_ = lean_box(0);
v_i_578_ = ((size_t)0ULL);
v___x_579_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_575_, v_vs_576_, v_x_558_, v___x_577_, v_i_578_);
return v___x_579_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_580_, lean_object* v_x_581_, lean_object* v_x_582_){
_start:
{
size_t v_x_321__boxed_583_; lean_object* v_res_584_; 
v_x_321__boxed_583_ = lean_unbox_usize(v_x_581_);
lean_dec(v_x_581_);
v_res_584_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_580_, v_x_321__boxed_583_, v_x_582_);
lean_dec_ref(v_x_582_);
lean_dec_ref(v_x_580_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(lean_object* v_x_585_, lean_object* v_x_586_){
_start:
{
uint64_t v___x_587_; size_t v___x_588_; lean_object* v___x_589_; 
v___x_587_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_586_);
v___x_588_ = lean_uint64_to_usize(v___x_587_);
v___x_589_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_585_, v___x_588_, v_x_586_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg___boxed(lean_object* v_x_590_, lean_object* v_x_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_590_, v_x_591_);
lean_dec_ref(v_x_591_);
lean_dec_ref(v_x_590_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(lean_object* v_s_593_, lean_object* v_lin_594_){
_start:
{
lean_object* v_ordered_595_; lean_object* v_index_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_616_; 
v_ordered_595_ = lean_ctor_get(v_s_593_, 0);
v_index_596_ = lean_ctor_get(v_s_593_, 1);
v_isSharedCheck_616_ = !lean_is_exclusive(v_s_593_);
if (v_isSharedCheck_616_ == 0)
{
v___x_598_ = v_s_593_;
v_isShared_599_ = v_isSharedCheck_616_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_index_596_);
lean_inc(v_ordered_595_);
lean_dec(v_s_593_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_616_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_600_; 
v___x_600_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_596_, v_lin_594_);
lean_dec_ref(v_index_596_);
if (!lean_is_scalar(v___x_600_))
{
lean_object* v_val_602_; lean_object* v___x_603_; 
v_val_602_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_val_602_);
lean_dec_ref_known(v___x_600_, 1);
v___x_603_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_ordered_595_, v_val_602_);
lean_dec(v_ordered_595_);
if (!lean_is_scalar(v___x_603_))
{
lean_object* v_val_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_615_; 
v_val_605_ = lean_ctor_get(v___x_603_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_615_ == 0)
{
v___x_607_ = v___x_603_;
v_isShared_608_ = v_isSharedCheck_615_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_val_605_);
lean_dec(v___x_603_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_615_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_610_; 
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 1, v_val_605_);
lean_ctor_set(v___x_598_, 0, v_val_602_);
v___x_610_ = v___x_598_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_val_602_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_val_605_);
v___x_610_ = v_reuseFailAlloc_614_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
lean_object* v___x_612_; 
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___x_610_);
v___x_612_ = v___x_607_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_610_);
v___x_612_ = v_reuseFailAlloc_613_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
return v___x_612_;
}
}
}
}
else
{
lean_object* v___x_604_; 
lean_dec(v_val_602_);
lean_del_object(v___x_598_);
v___x_604_ = lean_box(0);
return v___x_604_;
}
}
else
{
lean_object* v___x_601_; 
lean_del_object(v___x_598_);
lean_dec(v_ordered_595_);
v___x_601_ = lean_box(0);
return v___x_601_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f___boxed(lean_object* v_s_617_, lean_object* v_lin_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_s_617_, v_lin_618_);
lean_dec_ref(v_lin_618_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(lean_object* v_00_u03b2_620_, lean_object* v_x_621_, lean_object* v_x_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_621_, v_x_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_624_, lean_object* v_x_625_, lean_object* v_x_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(v_00_u03b2_624_, v_x_625_, v_x_626_);
lean_dec_ref(v_x_626_);
lean_dec_ref(v_x_625_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(lean_object* v_00_u03b4_628_, lean_object* v_t_629_, lean_object* v_k_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_629_, v_k_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___boxed(lean_object* v_00_u03b4_632_, lean_object* v_t_633_, lean_object* v_k_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(v_00_u03b4_632_, v_t_633_, v_k_634_);
lean_dec(v_k_634_);
lean_dec(v_t_633_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_636_, lean_object* v_x_637_, size_t v_x_638_, lean_object* v_x_639_){
_start:
{
lean_object* v___x_640_; 
v___x_640_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_637_, v_x_638_, v_x_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_641_, lean_object* v_x_642_, lean_object* v_x_643_, lean_object* v_x_644_){
_start:
{
size_t v_x_430__boxed_645_; lean_object* v_res_646_; 
v_x_430__boxed_645_ = lean_unbox_usize(v_x_643_);
lean_dec(v_x_643_);
v_res_646_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(v_00_u03b2_641_, v_x_642_, v_x_430__boxed_645_, v_x_644_);
lean_dec_ref(v_x_644_);
lean_dec_ref(v_x_642_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_647_, lean_object* v_keys_648_, lean_object* v_vals_649_, lean_object* v_heq_650_, lean_object* v_k_651_, lean_object* v_miss_652_, size_t v_i_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_648_, v_vals_649_, v_k_651_, v_miss_652_, v_i_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_655_, lean_object* v_keys_656_, lean_object* v_vals_657_, lean_object* v_heq_658_, lean_object* v_k_659_, lean_object* v_miss_660_, lean_object* v_i_661_){
_start:
{
size_t v_i_boxed_662_; lean_object* v_res_663_; 
v_i_boxed_662_ = lean_unbox_usize(v_i_661_);
lean_dec(v_i_661_);
v_res_663_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_655_, v_keys_656_, v_vals_657_, v_heq_658_, v_k_659_, v_miss_660_, v_i_boxed_662_);
lean_dec(v_miss_660_);
lean_dec_ref(v_k_659_);
lean_dec_ref(v_vals_657_);
lean_dec_ref(v_keys_656_);
return v_res_663_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(lean_object* v_00_u03b1_670_){
_start:
{
lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_671_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_672_ = l_Lean_Expr_isConstOf(v_00_u03b1_670_, v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; uint8_t v___x_674_; 
v___x_673_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3));
v___x_674_ = l_Lean_Expr_isConstOf(v_00_u03b1_670_, v___x_673_);
return v___x_674_;
}
else
{
return v___x_672_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___boxed(lean_object* v_00_u03b1_675_){
_start:
{
uint8_t v_res_676_; lean_object* v_r_677_; 
v_res_676_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_00_u03b1_675_);
lean_dec_ref(v_00_u03b1_675_);
v_r_677_ = lean_box(v_res_676_);
return v_r_677_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(lean_object* v_e_686_){
_start:
{
lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_687_ = l_Lean_Expr_cleanupAnnotations(v_e_686_);
v___x_688_ = l_Lean_Expr_isApp(v___x_687_);
if (v___x_688_ == 0)
{
lean_dec_ref(v___x_687_);
return v___x_688_;
}
else
{
lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_689_ = l_Lean_Expr_appFnCleanup___redArg(v___x_687_);
lean_dec_ref(v___x_687_);
v___x_690_ = l_Lean_Expr_isApp(v___x_689_);
if (v___x_690_ == 0)
{
lean_dec_ref(v___x_689_);
return v___x_690_;
}
else
{
lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_691_ = l_Lean_Expr_appFnCleanup___redArg(v___x_689_);
lean_dec_ref(v___x_689_);
v___x_692_ = l_Lean_Expr_isApp(v___x_691_);
if (v___x_692_ == 0)
{
lean_dec_ref(v___x_691_);
return v___x_692_;
}
else
{
lean_object* v___x_693_; lean_object* v___x_694_; uint8_t v___x_695_; 
v___x_693_ = l_Lean_Expr_appFnCleanup___redArg(v___x_691_);
v___x_694_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_695_ = l_Lean_Expr_isConstOf(v___x_693_, v___x_694_);
if (v___x_695_ == 0)
{
uint8_t v___x_696_; 
lean_dec_ref(v___x_691_);
v___x_696_ = l_Lean_Expr_isApp(v___x_693_);
if (v___x_696_ == 0)
{
lean_dec_ref(v___x_693_);
return v___x_696_;
}
else
{
lean_object* v___x_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v___x_697_ = l_Lean_Expr_appFnCleanup___redArg(v___x_693_);
v___x_698_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_699_ = l_Lean_Expr_isConstOf(v___x_697_, v___x_698_);
lean_dec_ref(v___x_697_);
if (v___x_699_ == 0)
{
lean_dec_ref(v___x_693_);
return v___x_699_;
}
else
{
lean_object* v_arg_700_; uint8_t v___x_701_; 
v_arg_700_ = lean_ctor_get(v___x_693_, 1);
lean_inc_ref(v_arg_700_);
lean_dec_ref(v___x_693_);
v___x_701_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_700_);
lean_dec_ref(v_arg_700_);
return v___x_701_;
}
}
}
else
{
lean_object* v_arg_702_; uint8_t v___x_703_; 
lean_dec_ref(v___x_693_);
v_arg_702_ = lean_ctor_get(v___x_691_, 1);
lean_inc_ref(v_arg_702_);
lean_dec_ref(v___x_691_);
v___x_703_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_702_);
lean_dec_ref(v_arg_702_);
return v___x_703_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___boxed(lean_object* v_e_704_){
_start:
{
uint8_t v_res_705_; lean_object* v_r_706_; 
v_res_705_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(v_e_704_);
lean_dec_ref(v_e_704_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(lean_object* v_e_707_, lean_object* v_a_708_){
_start:
{
lean_object* v___x_713_; 
v___x_713_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_707_, v_a_708_);
if (lean_ptr_tag(v___x_713_) == 0)
{
lean_object* v_a_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_787_; 
v_a_714_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_787_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_787_ == 0)
{
v___x_716_ = v___x_713_;
v_isShared_717_ = v_isSharedCheck_787_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_a_714_);
lean_dec(v___x_713_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_787_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; uint8_t v___x_719_; 
v___x_718_ = l_Lean_Expr_cleanupAnnotations(v_a_714_);
lean_dec(v_a_714_);
v___x_719_ = l_Lean_Expr_isApp(v___x_718_);
if (v___x_719_ == 0)
{
lean_dec_ref(v___x_718_);
lean_del_object(v___x_716_);
goto v___jp_710_;
}
else
{
lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_720_ = l_Lean_Expr_appFnCleanup___redArg(v___x_718_);
v___x_721_ = l_Lean_Expr_isApp(v___x_720_);
if (v___x_721_ == 0)
{
lean_dec_ref(v___x_720_);
lean_dec_ref(v___x_718_);
lean_del_object(v___x_716_);
goto v___jp_710_;
}
else
{
lean_object* v___x_722_; uint8_t v___x_723_; 
v___x_722_ = l_Lean_Expr_appFnCleanup___redArg(v___x_720_);
v___x_723_ = l_Lean_Expr_isApp(v___x_722_);
if (v___x_723_ == 0)
{
lean_dec_ref(v___x_722_);
lean_dec_ref(v___x_720_);
lean_dec_ref(v___x_718_);
lean_del_object(v___x_716_);
goto v___jp_710_;
}
else
{
lean_object* v_arg_724_; lean_object* v_arg_725_; lean_object* v_arg_726_; lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v_arg_724_ = lean_ctor_get(v___x_718_, 1);
lean_inc_ref(v_arg_724_);
lean_dec_ref(v___x_718_);
v_arg_725_ = lean_ctor_get(v___x_720_, 1);
lean_inc_ref(v_arg_725_);
lean_dec_ref(v___x_720_);
v_arg_726_ = lean_ctor_get(v___x_722_, 1);
lean_inc_ref(v_arg_726_);
v___x_727_ = l_Lean_Expr_appFnCleanup___redArg(v___x_722_);
lean_dec_ref(v___x_722_);
v___x_728_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_729_ = l_Lean_Expr_isConstOf(v___x_727_, v___x_728_);
if (v___x_729_ == 0)
{
uint8_t v___x_730_; 
v___x_730_ = l_Lean_Expr_isApp(v___x_727_);
if (v___x_730_ == 0)
{
lean_dec_ref(v___x_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
lean_del_object(v___x_716_);
goto v___jp_710_;
}
else
{
lean_object* v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_731_ = l_Lean_Expr_appFnCleanup___redArg(v___x_727_);
v___x_732_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_733_ = l_Lean_Expr_isConstOf(v___x_731_, v___x_732_);
lean_dec_ref(v___x_731_);
if (v___x_733_ == 0)
{
lean_dec_ref(v___x_727_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
lean_del_object(v___x_716_);
goto v___jp_710_;
}
else
{
lean_object* v_arg_734_; uint8_t v___x_735_; 
v_arg_734_ = lean_ctor_get(v___x_727_, 1);
lean_inc_ref(v_arg_734_);
lean_dec_ref(v___x_727_);
v___x_735_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_734_);
if (v___x_735_ == 0)
{
lean_object* v___x_736_; lean_object* v___x_738_; 
lean_dec_ref(v_arg_734_);
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
v___x_736_ = lean_box(0);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_736_);
v___x_738_ = v___x_716_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v___x_736_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
else
{
lean_object* v___x_740_; uint8_t v___x_741_; uint8_t v_____do__lift_743_; 
v___x_740_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_741_ = l_Lean_Expr_isConstOf(v_arg_734_, v___x_740_);
lean_dec_ref(v_arg_734_);
if (v___x_741_ == 0)
{
lean_object* v___x_753_; 
v___x_753_ = l_Lean_Meta_Structural_isInstLEInt___redArg(v_arg_726_, v_a_708_);
if (lean_ptr_tag(v___x_753_) == 0)
{
lean_object* v_a_754_; uint8_t v___x_755_; 
v_a_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_a_754_);
lean_dec_ref_known(v___x_753_, 1);
v___x_755_ = lean_unbox(v_a_754_);
lean_dec(v_a_754_);
v_____do__lift_743_ = v___x_755_;
goto v___jp_742_;
}
else
{
lean_object* v_a_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_763_; 
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
lean_del_object(v___x_716_);
v_a_756_ = lean_ctor_get(v___x_753_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_753_);
if (v_isSharedCheck_763_ == 0)
{
v___x_758_ = v___x_753_;
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_a_756_);
lean_dec(v___x_753_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_763_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_761_; 
if (v_isShared_759_ == 0)
{
v___x_761_ = v___x_758_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_756_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
else
{
lean_object* v___x_764_; 
v___x_764_ = l_Lean_Meta_Structural_isInstLENat___redArg(v_arg_726_, v_a_708_);
if (lean_ptr_tag(v___x_764_) == 0)
{
lean_object* v_a_765_; uint8_t v___x_766_; 
v_a_765_ = lean_ctor_get(v___x_764_, 0);
lean_inc(v_a_765_);
lean_dec_ref_known(v___x_764_, 1);
v___x_766_ = lean_unbox(v_a_765_);
lean_dec(v_a_765_);
v_____do__lift_743_ = v___x_766_;
goto v___jp_742_;
}
else
{
lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_774_; 
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
lean_del_object(v___x_716_);
v_a_767_ = lean_ctor_get(v___x_764_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_764_);
if (v_isSharedCheck_774_ == 0)
{
v___x_769_ = v___x_764_;
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_dec(v___x_764_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_772_; 
if (v_isShared_770_ == 0)
{
v___x_772_ = v___x_769_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_767_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
v___jp_742_:
{
if (v_____do__lift_743_ == 0)
{
lean_object* v___x_744_; lean_object* v___x_746_; 
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
v___x_744_ = lean_box(0);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_744_);
v___x_746_ = v___x_716_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_744_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
else
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_751_; 
v___x_748_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_748_, 0, v_arg_725_);
lean_ctor_set(v___x_748_, 1, v_arg_724_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*2, v___x_729_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*2 + 1, v___x_741_);
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_749_);
v___x_751_ = v___x_716_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___x_749_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
}
}
}
}
}
else
{
uint8_t v___x_775_; 
lean_dec_ref(v___x_727_);
v___x_775_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_726_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; lean_object* v___x_778_; 
lean_dec_ref(v_arg_726_);
lean_dec_ref(v_arg_725_);
lean_dec_ref(v_arg_724_);
v___x_776_ = lean_box(0);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_776_);
v___x_778_ = v___x_716_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_776_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
else
{
lean_object* v___x_780_; uint8_t v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_785_; 
v___x_780_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_781_ = l_Lean_Expr_isConstOf(v_arg_726_, v___x_780_);
lean_dec_ref(v_arg_726_);
v___x_782_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_782_, 0, v_arg_725_);
lean_ctor_set(v___x_782_, 1, v_arg_724_);
lean_ctor_set_uint8(v___x_782_, sizeof(void*)*2, v___x_729_);
lean_ctor_set_uint8(v___x_782_, sizeof(void*)*2 + 1, v___x_781_);
v___x_783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_783_);
v___x_785_ = v___x_716_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_783_);
v___x_785_ = v_reuseFailAlloc_786_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
return v___x_785_;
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
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
v_a_788_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v___x_713_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v___x_713_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_a_788_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
v___jp_710_:
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = lean_box(0);
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg___boxed(lean_object* v_e_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_796_, v_a_797_);
lean_dec(v_a_797_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(lean_object* v_e_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_800_, v_a_802_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___boxed(lean_object* v_e_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(v_e_807_, v_a_808_, v_a_809_, v_a_810_, v_a_811_);
lean_dec(v_a_811_);
lean_dec_ref(v_a_810_);
lean_dec(v_a_809_);
lean_dec_ref(v_a_808_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry_spec__0(lean_object* v_a_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = lean_nat_to_int(v_a_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(lean_object* v_p_816_, lean_object* v_atom_817_, lean_object* v_entries_818_){
_start:
{
lean_object* v_k_819_; lean_object* v___x_820_; lean_object* v_lin_821_; lean_object* v___y_823_; 
v_k_819_ = l_Int_Internal_Linear_Poly_getConst(v_p_816_);
v___x_820_ = lean_int_neg(v_k_819_);
v_lin_821_ = l_Int_Internal_Linear_Poly_addConst(v_p_816_, v___x_820_);
lean_dec(v___x_820_);
if (lean_ptr_tag(v_lin_821_) == 0)
{
lean_dec_ref_known(v_lin_821_, 1);
lean_dec(v_k_819_);
lean_dec_ref(v_atom_817_);
return v_entries_818_;
}
else
{
lean_object* v_ordered_827_; 
v_ordered_827_ = lean_ctor_get(v_entries_818_, 0);
if (!lean_is_scalar(v_ordered_827_))
{
lean_object* v_size_828_; 
v_size_828_ = lean_ctor_get(v_ordered_827_, 0);
lean_inc(v_size_828_);
v___y_823_ = v_size_828_;
goto v___jp_822_;
}
else
{
lean_object* v___x_829_; 
v___x_829_ = lean_unsigned_to_nat(0u);
v___y_823_ = v___x_829_;
goto v___jp_822_;
}
}
v___jp_822_:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_824_ = lean_nat_to_int(v___y_823_);
v___x_825_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_825_, 0, v_lin_821_);
lean_ctor_set(v___x_825_, 1, v_k_819_);
lean_ctor_set(v___x_825_, 2, v_atom_817_);
v___x_826_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_entries_818_, v___x_824_, v___x_825_);
return v___x_826_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0(void){
_start:
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = lean_unsigned_to_nat(1u);
v___x_831_ = lean_nat_to_int(v___x_830_);
return v___x_831_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1(void){
_start:
{
lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_832_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_833_ = lean_int_neg(v___x_832_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(lean_object* v_gen_845_, lean_object* v_c_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_c_846_, v_a_854_);
if (lean_ptr_tag(v___x_858_) == 0)
{
lean_object* v_a_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_970_; 
v_a_859_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_970_ == 0)
{
v___x_861_ = v___x_858_;
v_isShared_862_ = v_isSharedCheck_970_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_a_859_);
lean_dec(v___x_858_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_970_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
if (lean_obj_tag(v_a_859_) == 1)
{
lean_object* v_val_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_965_; 
lean_del_object(v___x_861_);
v_val_863_ = lean_ctor_get(v_a_859_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v_a_859_);
if (v_isSharedCheck_965_ == 0)
{
v___x_865_ = v_a_859_;
v_isShared_866_ = v_isSharedCheck_965_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_val_863_);
lean_dec(v_a_859_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_965_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v_a_867_; lean_object* v_b_868_; uint8_t v_isEq_869_; uint8_t v_isNat_870_; lean_object* v_fst_872_; lean_object* v_fst_873_; lean_object* v_snd_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; 
v_a_867_ = lean_ctor_get(v_val_863_, 0);
lean_inc_ref(v_a_867_);
v_b_868_ = lean_ctor_get(v_val_863_, 1);
lean_inc_ref(v_b_868_);
v_isEq_869_ = lean_ctor_get_uint8(v_val_863_, sizeof(void*)*2);
v_isNat_870_ = lean_ctor_get_uint8(v_val_863_, sizeof(void*)*2 + 1);
lean_dec(v_val_863_);
if (v_isNat_870_ == 0)
{
lean_object* v___x_930_; 
lean_del_object(v___x_865_);
v___x_930_ = lean_box(0);
v_fst_872_ = v_a_867_;
v_fst_873_ = v_b_868_;
v_snd_874_ = v___x_930_;
v___y_875_ = v_a_847_;
v___y_876_ = v_a_848_;
v___y_877_ = v_a_849_;
v___y_878_ = v_a_850_;
v___y_879_ = v_a_851_;
v___y_880_ = v_a_852_;
v___y_881_ = v_a_853_;
v___y_882_ = v_a_854_;
v___y_883_ = v_a_855_;
v___y_884_ = v_a_856_;
goto v___jp_871_;
}
else
{
lean_object* v___x_931_; 
lean_inc_ref(v_a_867_);
v___x_931_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_a_867_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_);
if (lean_ptr_tag(v___x_931_) == 0)
{
lean_object* v_a_932_; lean_object* v_fst_933_; lean_object* v_snd_934_; lean_object* v___x_935_; 
v_a_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_932_);
lean_dec_ref_known(v___x_931_, 1);
v_fst_933_ = lean_ctor_get(v_a_932_, 0);
lean_inc(v_fst_933_);
v_snd_934_ = lean_ctor_get(v_a_932_, 1);
lean_inc(v_snd_934_);
lean_dec(v_a_932_);
lean_inc_ref(v_b_868_);
v___x_935_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_b_868_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_);
if (lean_ptr_tag(v___x_935_) == 0)
{
lean_object* v_a_936_; lean_object* v_fst_937_; lean_object* v_snd_938_; lean_object* v___y_940_; 
v_a_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_a_936_);
lean_dec_ref_known(v___x_935_, 1);
v_fst_937_ = lean_ctor_get(v_a_936_, 0);
lean_inc(v_fst_937_);
v_snd_938_ = lean_ctor_get(v_a_936_, 1);
lean_inc(v_snd_938_);
lean_dec(v_a_936_);
if (v_isEq_869_ == 0)
{
lean_object* v___x_947_; 
v___x_947_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4));
v___y_940_ = v___x_947_;
goto v___jp_939_;
}
else
{
lean_object* v___x_948_; 
v___x_948_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6));
v___y_940_ = v___x_948_;
goto v___jp_939_;
}
v___jp_939_:
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_945_; 
v___x_941_ = lean_box(0);
lean_inc(v___y_940_);
v___x_942_ = l_Lean_mkConst(v___y_940_, v___x_941_);
lean_inc(v_fst_937_);
lean_inc(v_fst_933_);
v___x_943_ = l_Lean_mkApp6(v___x_942_, v_a_867_, v_b_868_, v_fst_933_, v_fst_937_, v_snd_934_, v_snd_938_);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_943_);
v___x_945_ = v___x_865_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v___x_943_);
v___x_945_ = v_reuseFailAlloc_946_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
v_fst_872_ = v_fst_933_;
v_fst_873_ = v_fst_937_;
v_snd_874_ = v___x_945_;
v___y_875_ = v_a_847_;
v___y_876_ = v_a_848_;
v___y_877_ = v_a_849_;
v___y_878_ = v_a_850_;
v___y_879_ = v_a_851_;
v___y_880_ = v_a_852_;
v___y_881_ = v_a_853_;
v___y_882_ = v_a_854_;
v___y_883_ = v_a_855_;
v___y_884_ = v_a_856_;
goto v___jp_871_;
}
}
}
else
{
lean_object* v_a_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_956_; 
lean_dec(v_snd_934_);
lean_dec(v_fst_933_);
lean_dec_ref(v_b_868_);
lean_dec_ref(v_a_867_);
lean_del_object(v___x_865_);
lean_dec(v_gen_845_);
v_a_949_ = lean_ctor_get(v___x_935_, 0);
v_isSharedCheck_956_ = !lean_is_exclusive(v___x_935_);
if (v_isSharedCheck_956_ == 0)
{
v___x_951_ = v___x_935_;
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_a_949_);
lean_dec(v___x_935_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_956_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v___x_954_; 
if (v_isShared_952_ == 0)
{
v___x_954_ = v___x_951_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_a_949_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
else
{
lean_object* v_a_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_964_; 
lean_dec_ref(v_b_868_);
lean_dec_ref(v_a_867_);
lean_del_object(v___x_865_);
lean_dec(v_gen_845_);
v_a_957_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_964_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_964_ == 0)
{
v___x_959_ = v___x_931_;
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_a_957_);
lean_dec(v___x_931_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_962_; 
if (v_isShared_960_ == 0)
{
v___x_962_ = v___x_959_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_a_957_);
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
v___jp_871_:
{
lean_object* v___x_885_; 
lean_inc(v_gen_845_);
v___x_885_ = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_872_, v_gen_845_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_);
if (lean_ptr_tag(v___x_885_) == 0)
{
lean_object* v_a_886_; lean_object* v___x_887_; 
v_a_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_a_886_);
lean_dec_ref_known(v___x_885_, 1);
v___x_887_ = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_873_, v_gen_845_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_);
if (lean_ptr_tag(v___x_887_) == 0)
{
lean_object* v_a_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_913_; 
v_a_888_ = lean_ctor_get(v___x_887_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_913_ == 0)
{
v___x_890_ = v___x_887_;
v_isShared_891_ = v_isSharedCheck_913_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_a_888_);
lean_dec(v___x_887_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_913_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
lean_inc(v_a_888_);
lean_inc(v_a_886_);
v___x_892_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_892_, 0, v_a_886_);
lean_ctor_set(v___x_892_, 1, v_a_888_);
v___x_893_ = l_Int_Internal_Linear_Expr_norm(v___x_892_);
lean_dec_ref_known(v___x_892_, 2);
if (v_isEq_869_ == 0)
{
uint8_t v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_899_; 
v___x_894_ = 0;
v___x_895_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_895_, 0, v_snd_874_);
lean_ctor_set(v___x_895_, 1, v_a_886_);
lean_ctor_set(v___x_895_, 2, v_a_888_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*3, v___x_894_);
v___x_896_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_897_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_893_, v___x_895_, v___x_896_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 0, v___x_897_);
v___x_899_ = v___x_890_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_897_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
else
{
lean_object* v___x_901_; lean_object* v___x_902_; uint8_t v___x_903_; lean_object* v___x_904_; uint8_t v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_911_; 
v___x_901_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
lean_inc_ref(v___x_893_);
v___x_902_ = l_Int_Internal_Linear_Poly_mul(v___x_893_, v___x_901_);
v___x_903_ = 2;
lean_inc(v_a_888_);
lean_inc(v_a_886_);
lean_inc(v_snd_874_);
v___x_904_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_904_, 0, v_snd_874_);
lean_ctor_set(v___x_904_, 1, v_a_886_);
lean_ctor_set(v___x_904_, 2, v_a_888_);
lean_ctor_set_uint8(v___x_904_, sizeof(void*)*3, v___x_903_);
v___x_905_ = 1;
v___x_906_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_906_, 0, v_snd_874_);
lean_ctor_set(v___x_906_, 1, v_a_886_);
lean_ctor_set(v___x_906_, 2, v_a_888_);
lean_ctor_set_uint8(v___x_906_, sizeof(void*)*3, v___x_905_);
v___x_907_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_908_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_893_, v___x_906_, v___x_907_);
v___x_909_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_902_, v___x_904_, v___x_908_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 0, v___x_909_);
v___x_911_ = v___x_890_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_909_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
}
else
{
lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_921_; 
lean_dec(v_a_886_);
lean_dec(v_snd_874_);
v_a_914_ = lean_ctor_get(v___x_887_, 0);
v_isSharedCheck_921_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_921_ == 0)
{
v___x_916_ = v___x_887_;
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_dec(v___x_887_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_921_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_919_; 
if (v_isShared_917_ == 0)
{
v___x_919_ = v___x_916_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_a_914_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
else
{
lean_object* v_a_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_929_; 
lean_dec(v_snd_874_);
lean_dec_ref(v_fst_873_);
lean_dec(v_gen_845_);
v_a_922_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_929_ == 0)
{
v___x_924_ = v___x_885_;
v_isShared_925_ = v_isSharedCheck_929_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_a_922_);
lean_dec(v___x_885_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_929_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_927_; 
if (v_isShared_925_ == 0)
{
v___x_927_ = v___x_924_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_a_922_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
}
}
}
else
{
lean_object* v___x_966_; lean_object* v___x_968_; 
lean_dec(v_a_859_);
lean_dec(v_gen_845_);
v___x_966_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v___x_966_);
v___x_968_ = v___x_861_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_966_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
}
else
{
lean_object* v_a_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_978_; 
lean_dec(v_gen_845_);
v_a_971_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_978_ == 0)
{
v___x_973_ = v___x_858_;
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_a_971_);
lean_dec(v___x_858_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_976_; 
if (v_isShared_974_ == 0)
{
v___x_976_ = v___x_973_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_a_971_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___boxed(lean_object* v_gen_979_, lean_object* v_c_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_){
_start:
{
lean_object* v_res_992_; 
v_res_992_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_gen_979_, v_c_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_);
lean_dec(v_a_990_);
lean_dec_ref(v_a_989_);
lean_dec(v_a_988_);
lean_dec_ref(v_a_987_);
lean_dec(v_a_986_);
lean_dec_ref(v_a_985_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec(v_a_981_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(lean_object* v_b_993_, lean_object* v_k_994_, lean_object* v_t_995_){
_start:
{
if (!lean_is_scalar(v_t_995_))
{
lean_object* v_size_996_; lean_object* v_k_997_; lean_object* v_v_998_; lean_object* v_l_999_; lean_object* v_r_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1023_; 
v_size_996_ = lean_ctor_get(v_t_995_, 0);
v_k_997_ = lean_ctor_get(v_t_995_, 1);
v_v_998_ = lean_ctor_get(v_t_995_, 2);
v_l_999_ = lean_ctor_get(v_t_995_, 3);
v_r_1000_ = lean_ctor_get(v_t_995_, 4);
v_isSharedCheck_1023_ = !lean_is_exclusive(v_t_995_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1002_ = v_t_995_;
v_isShared_1003_ = v_isSharedCheck_1023_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_r_1000_);
lean_inc(v_l_999_);
lean_inc(v_v_998_);
lean_inc(v_k_997_);
lean_inc(v_size_996_);
lean_dec(v_t_995_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1023_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
uint8_t v___x_1004_; 
v___x_1004_ = lean_int_dec_lt(v_k_994_, v_k_997_);
if (v___x_1004_ == 0)
{
uint8_t v___x_1005_; 
v___x_1005_ = lean_int_dec_eq(v_k_994_, v_k_997_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1006_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_993_, v_k_994_, v_r_1000_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 4, v___x_1006_);
v___x_1008_ = v___x_1002_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_size_996_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_k_997_);
lean_ctor_set(v_reuseFailAlloc_1009_, 2, v_v_998_);
lean_ctor_set(v_reuseFailAlloc_1009_, 3, v_l_999_);
lean_ctor_set(v_reuseFailAlloc_1009_, 4, v___x_1006_);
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
lean_object* v_k_1010_; lean_object* v_k_1011_; uint8_t v___x_1012_; 
lean_dec(v_k_997_);
v_k_1010_ = lean_ctor_get(v_v_998_, 1);
v_k_1011_ = lean_ctor_get(v_b_993_, 1);
v___x_1012_ = lean_int_dec_lt(v_k_1010_, v_k_1011_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1014_; 
lean_dec_ref(v_b_993_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 1, v_k_994_);
v___x_1014_ = v___x_1002_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_size_996_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_k_994_);
lean_ctor_set(v_reuseFailAlloc_1015_, 2, v_v_998_);
lean_ctor_set(v_reuseFailAlloc_1015_, 3, v_l_999_);
lean_ctor_set(v_reuseFailAlloc_1015_, 4, v_r_1000_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
else
{
lean_object* v___x_1017_; 
lean_dec(v_v_998_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 2, v_b_993_);
lean_ctor_set(v___x_1002_, 1, v_k_994_);
v___x_1017_ = v___x_1002_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_size_996_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_k_994_);
lean_ctor_set(v_reuseFailAlloc_1018_, 2, v_b_993_);
lean_ctor_set(v_reuseFailAlloc_1018_, 3, v_l_999_);
lean_ctor_set(v_reuseFailAlloc_1018_, 4, v_r_1000_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
else
{
lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1019_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_993_, v_k_994_, v_l_999_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 3, v___x_1019_);
v___x_1021_ = v___x_1002_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_size_996_);
lean_ctor_set(v_reuseFailAlloc_1022_, 1, v_k_997_);
lean_ctor_set(v_reuseFailAlloc_1022_, 2, v_v_998_);
lean_ctor_set(v_reuseFailAlloc_1022_, 3, v___x_1019_);
lean_ctor_set(v_reuseFailAlloc_1022_, 4, v_r_1000_);
v___x_1021_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
return v___x_1021_;
}
}
}
}
else
{
lean_dec(v_k_994_);
lean_dec_ref(v_b_993_);
return v_t_995_;
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = lean_unsigned_to_nat(0u);
v___x_1025_ = lean_nat_to_int(v___x_1024_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(lean_object* v_init_1026_, lean_object* v_x_1027_){
_start:
{
if (!lean_is_scalar(v_x_1027_))
{
lean_object* v_v_1028_; lean_object* v_l_1029_; lean_object* v_r_1030_; lean_object* v___x_1031_; lean_object* v_ordered_1032_; lean_object* v_index_1033_; lean_object* v_lin_1034_; lean_object* v___x_1035_; 
v_v_1028_ = lean_ctor_get(v_x_1027_, 2);
lean_inc(v_v_1028_);
v_l_1029_ = lean_ctor_get(v_x_1027_, 3);
lean_inc(v_l_1029_);
v_r_1030_ = lean_ctor_get(v_x_1027_, 4);
lean_inc(v_r_1030_);
lean_dec_ref_known(v_x_1027_, 5);
v___x_1031_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1026_, v_l_1029_);
v_ordered_1032_ = lean_ctor_get(v___x_1031_, 0);
v_index_1033_ = lean_ctor_get(v___x_1031_, 1);
v_lin_1034_ = lean_ctor_get(v_v_1028_, 0);
v___x_1035_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_1033_, v_lin_1034_);
if (lean_obj_tag(v___x_1035_) == 1)
{
lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1045_; 
lean_inc_ref(v_index_1033_);
lean_inc(v_ordered_1032_);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1031_);
if (v_isSharedCheck_1045_ == 0)
{
lean_object* v_unused_1046_; lean_object* v_unused_1047_; 
v_unused_1046_ = lean_ctor_get(v___x_1031_, 1);
lean_dec(v_unused_1046_);
v_unused_1047_ = lean_ctor_get(v___x_1031_, 0);
lean_dec(v_unused_1047_);
v___x_1037_ = v___x_1031_;
v_isShared_1038_ = v_isSharedCheck_1045_;
goto v_resetjp_1036_;
}
else
{
lean_dec(v___x_1031_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1045_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v_val_1039_; lean_object* v___x_1040_; lean_object* v___x_1042_; 
v_val_1039_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_val_1039_);
lean_dec_ref_known(v___x_1035_, 1);
v___x_1040_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_v_1028_, v_val_1039_, v_ordered_1032_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v___x_1040_);
v___x_1042_ = v___x_1037_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_index_1033_);
v___x_1042_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
v_init_1026_ = v___x_1042_;
v_x_1027_ = v_r_1030_;
goto _start;
}
}
}
else
{
lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
lean_dec(v___x_1035_);
v___x_1048_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1049_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_ordered_1032_, v___x_1048_);
v___x_1050_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_1051_ = lean_int_add(v___x_1049_, v___x_1050_);
lean_dec(v___x_1049_);
v___x_1052_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1031_, v___x_1051_, v_v_1028_);
v_init_1026_ = v___x_1052_;
v_x_1027_ = v_r_1030_;
goto _start;
}
}
else
{
return v_init_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(lean_object* v_k_1054_, lean_object* v_t_1055_){
_start:
{
if (!lean_is_scalar(v_t_1055_))
{
lean_object* v_k_1056_; lean_object* v_v_1057_; lean_object* v_l_1058_; lean_object* v_r_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1714_; 
v_k_1056_ = lean_ctor_get(v_t_1055_, 1);
v_v_1057_ = lean_ctor_get(v_t_1055_, 2);
v_l_1058_ = lean_ctor_get(v_t_1055_, 3);
v_r_1059_ = lean_ctor_get(v_t_1055_, 4);
v_isSharedCheck_1714_ = !lean_is_exclusive(v_t_1055_);
if (v_isSharedCheck_1714_ == 0)
{
lean_object* v_unused_1715_; 
v_unused_1715_ = lean_ctor_get(v_t_1055_, 0);
lean_dec(v_unused_1715_);
v___x_1061_ = v_t_1055_;
v_isShared_1062_ = v_isSharedCheck_1714_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_r_1059_);
lean_inc(v_l_1058_);
lean_inc(v_v_1057_);
lean_inc(v_k_1056_);
lean_dec(v_t_1055_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1714_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
uint8_t v___x_1063_; 
v___x_1063_ = lean_int_dec_lt(v_k_1054_, v_k_1056_);
if (v___x_1063_ == 0)
{
uint8_t v___x_1064_; 
v___x_1064_ = lean_int_dec_eq(v_k_1054_, v_k_1056_);
if (v___x_1064_ == 0)
{
lean_object* v_impl_1065_; lean_object* v___x_1066_; 
v_impl_1065_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1054_, v_r_1059_);
v___x_1066_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1065_))
{
if (!lean_is_scalar(v_l_1058_))
{
lean_object* v_size_1067_; lean_object* v_size_1068_; lean_object* v_k_1069_; lean_object* v_v_1070_; lean_object* v_l_1071_; lean_object* v_r_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; uint8_t v___x_1075_; 
v_size_1067_ = lean_ctor_get(v_impl_1065_, 0);
v_size_1068_ = lean_ctor_get(v_l_1058_, 0);
v_k_1069_ = lean_ctor_get(v_l_1058_, 1);
v_v_1070_ = lean_ctor_get(v_l_1058_, 2);
v_l_1071_ = lean_ctor_get(v_l_1058_, 3);
v_r_1072_ = lean_ctor_get(v_l_1058_, 4);
lean_inc(v_r_1072_);
v___x_1073_ = lean_unsigned_to_nat(3u);
v___x_1074_ = lean_nat_mul(v___x_1073_, v_size_1067_);
v___x_1075_ = lean_nat_dec_lt(v___x_1074_, v_size_1068_);
lean_dec(v___x_1074_);
if (v___x_1075_ == 0)
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1079_; 
lean_dec(v_r_1072_);
v___x_1076_ = lean_nat_add(v___x_1066_, v_size_1068_);
v___x_1077_ = lean_nat_add(v___x_1076_, v_size_1067_);
lean_dec(v___x_1076_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_impl_1065_);
lean_ctor_set(v___x_1061_, 0, v___x_1077_);
v___x_1079_ = v___x_1061_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v___x_1077_);
lean_ctor_set(v_reuseFailAlloc_1080_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1080_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1080_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1080_, 4, v_impl_1065_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
else
{
lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1146_; 
lean_inc(v_l_1071_);
lean_inc(v_v_1070_);
lean_inc(v_k_1069_);
lean_inc(v_size_1068_);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1146_ == 0)
{
lean_object* v_unused_1147_; lean_object* v_unused_1148_; lean_object* v_unused_1149_; lean_object* v_unused_1150_; lean_object* v_unused_1151_; 
v_unused_1147_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1147_);
v_unused_1148_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1148_);
v_unused_1149_ = lean_ctor_get(v_l_1058_, 2);
lean_dec(v_unused_1149_);
v_unused_1150_ = lean_ctor_get(v_l_1058_, 1);
lean_dec(v_unused_1150_);
v_unused_1151_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1151_);
v___x_1082_ = v_l_1058_;
v_isShared_1083_ = v_isSharedCheck_1146_;
goto v_resetjp_1081_;
}
else
{
lean_dec(v_l_1058_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1146_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v_size_1084_; lean_object* v_size_1085_; lean_object* v_k_1086_; lean_object* v_v_1087_; lean_object* v_l_1088_; lean_object* v_r_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; 
v_size_1084_ = lean_ctor_get(v_l_1071_, 0);
v_size_1085_ = lean_ctor_get(v_r_1072_, 0);
v_k_1086_ = lean_ctor_get(v_r_1072_, 1);
v_v_1087_ = lean_ctor_get(v_r_1072_, 2);
v_l_1088_ = lean_ctor_get(v_r_1072_, 3);
v_r_1089_ = lean_ctor_get(v_r_1072_, 4);
v___x_1090_ = lean_unsigned_to_nat(2u);
v___x_1091_ = lean_nat_mul(v___x_1090_, v_size_1084_);
v___x_1092_ = lean_nat_dec_lt(v_size_1085_, v___x_1091_);
lean_dec(v___x_1091_);
if (v___x_1092_ == 0)
{
lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1121_; 
lean_inc(v_r_1089_);
lean_inc(v_l_1088_);
lean_inc(v_v_1087_);
lean_inc(v_k_1086_);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_r_1072_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; lean_object* v_unused_1123_; lean_object* v_unused_1124_; lean_object* v_unused_1125_; lean_object* v_unused_1126_; 
v_unused_1122_ = lean_ctor_get(v_r_1072_, 4);
lean_dec(v_unused_1122_);
v_unused_1123_ = lean_ctor_get(v_r_1072_, 3);
lean_dec(v_unused_1123_);
v_unused_1124_ = lean_ctor_get(v_r_1072_, 2);
lean_dec(v_unused_1124_);
v_unused_1125_ = lean_ctor_get(v_r_1072_, 1);
lean_dec(v_unused_1125_);
v_unused_1126_ = lean_ctor_get(v_r_1072_, 0);
lean_dec(v_unused_1126_);
v___x_1094_ = v_r_1072_;
v_isShared_1095_ = v_isSharedCheck_1121_;
goto v_resetjp_1093_;
}
else
{
lean_dec(v_r_1072_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1121_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___x_1109_; lean_object* v___y_1111_; 
v___x_1096_ = lean_nat_add(v___x_1066_, v_size_1068_);
lean_dec(v_size_1068_);
v___x_1097_ = lean_nat_add(v___x_1096_, v_size_1067_);
lean_dec(v___x_1096_);
v___x_1109_ = lean_nat_add(v___x_1066_, v_size_1084_);
if (!lean_is_scalar(v_l_1088_))
{
lean_object* v_size_1119_; 
v_size_1119_ = lean_ctor_get(v_l_1088_, 0);
lean_inc(v_size_1119_);
v___y_1111_ = v_size_1119_;
goto v___jp_1110_;
}
else
{
lean_object* v___x_1120_; 
v___x_1120_ = lean_unsigned_to_nat(0u);
v___y_1111_ = v___x_1120_;
goto v___jp_1110_;
}
v___jp_1098_:
{
lean_object* v___x_1102_; lean_object* v___x_1104_; 
v___x_1102_ = lean_nat_add(v___y_1100_, v___y_1101_);
lean_dec(v___y_1101_);
lean_dec(v___y_1100_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 4, v_impl_1065_);
lean_ctor_set(v___x_1094_, 3, v_r_1089_);
lean_ctor_set(v___x_1094_, 2, v_v_1057_);
lean_ctor_set(v___x_1094_, 1, v_k_1056_);
lean_ctor_set(v___x_1094_, 0, v___x_1102_);
v___x_1104_ = v___x_1094_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1108_; 
v_reuseFailAlloc_1108_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1108_, 0, v___x_1102_);
lean_ctor_set(v_reuseFailAlloc_1108_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1108_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1108_, 3, v_r_1089_);
lean_ctor_set(v_reuseFailAlloc_1108_, 4, v_impl_1065_);
v___x_1104_ = v_reuseFailAlloc_1108_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
lean_object* v___x_1106_; 
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 4, v___x_1104_);
lean_ctor_set(v___x_1082_, 3, v___y_1099_);
lean_ctor_set(v___x_1082_, 2, v_v_1087_);
lean_ctor_set(v___x_1082_, 1, v_k_1086_);
lean_ctor_set(v___x_1082_, 0, v___x_1097_);
v___x_1106_ = v___x_1082_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v___x_1097_);
lean_ctor_set(v_reuseFailAlloc_1107_, 1, v_k_1086_);
lean_ctor_set(v_reuseFailAlloc_1107_, 2, v_v_1087_);
lean_ctor_set(v_reuseFailAlloc_1107_, 3, v___y_1099_);
lean_ctor_set(v_reuseFailAlloc_1107_, 4, v___x_1104_);
v___x_1106_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
return v___x_1106_;
}
}
}
v___jp_1110_:
{
lean_object* v___x_1112_; lean_object* v___x_1114_; 
v___x_1112_ = lean_nat_add(v___x_1109_, v___y_1111_);
lean_dec(v___y_1111_);
lean_dec(v___x_1109_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_l_1088_);
lean_ctor_set(v___x_1061_, 3, v_l_1071_);
lean_ctor_set(v___x_1061_, 2, v_v_1070_);
lean_ctor_set(v___x_1061_, 1, v_k_1069_);
lean_ctor_set(v___x_1061_, 0, v___x_1112_);
v___x_1114_ = v___x_1061_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v___x_1112_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v_k_1069_);
lean_ctor_set(v_reuseFailAlloc_1118_, 2, v_v_1070_);
lean_ctor_set(v_reuseFailAlloc_1118_, 3, v_l_1071_);
lean_ctor_set(v_reuseFailAlloc_1118_, 4, v_l_1088_);
v___x_1114_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_nat_add(v___x_1066_, v_size_1067_);
if (!lean_is_scalar(v_r_1089_))
{
lean_object* v_size_1116_; 
v_size_1116_ = lean_ctor_get(v_r_1089_, 0);
lean_inc(v_size_1116_);
v___y_1099_ = v___x_1114_;
v___y_1100_ = v___x_1115_;
v___y_1101_ = v_size_1116_;
goto v___jp_1098_;
}
else
{
lean_object* v___x_1117_; 
v___x_1117_ = lean_unsigned_to_nat(0u);
v___y_1099_ = v___x_1114_;
v___y_1100_ = v___x_1115_;
v___y_1101_ = v___x_1117_;
goto v___jp_1098_;
}
}
}
}
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
lean_del_object(v___x_1061_);
v___x_1127_ = lean_nat_add(v___x_1066_, v_size_1068_);
lean_dec(v_size_1068_);
v___x_1128_ = lean_nat_add(v___x_1127_, v_size_1067_);
lean_dec(v___x_1127_);
v___x_1129_ = lean_nat_add(v___x_1066_, v_size_1067_);
v___x_1130_ = lean_nat_add(v___x_1129_, v_size_1085_);
lean_dec(v___x_1129_);
lean_inc_ref(v_impl_1065_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 4, v_impl_1065_);
lean_ctor_set(v___x_1082_, 3, v_r_1072_);
lean_ctor_set(v___x_1082_, 2, v_v_1057_);
lean_ctor_set(v___x_1082_, 1, v_k_1056_);
lean_ctor_set(v___x_1082_, 0, v___x_1130_);
v___x_1132_ = v___x_1082_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1145_, 3, v_r_1072_);
lean_ctor_set(v_reuseFailAlloc_1145_, 4, v_impl_1065_);
v___x_1132_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
lean_object* v___x_1134_; uint8_t v_isShared_1135_; uint8_t v_isSharedCheck_1139_; 
v_isSharedCheck_1139_ = !lean_is_exclusive(v_impl_1065_);
if (v_isSharedCheck_1139_ == 0)
{
lean_object* v_unused_1140_; lean_object* v_unused_1141_; lean_object* v_unused_1142_; lean_object* v_unused_1143_; lean_object* v_unused_1144_; 
v_unused_1140_ = lean_ctor_get(v_impl_1065_, 4);
lean_dec(v_unused_1140_);
v_unused_1141_ = lean_ctor_get(v_impl_1065_, 3);
lean_dec(v_unused_1141_);
v_unused_1142_ = lean_ctor_get(v_impl_1065_, 2);
lean_dec(v_unused_1142_);
v_unused_1143_ = lean_ctor_get(v_impl_1065_, 1);
lean_dec(v_unused_1143_);
v_unused_1144_ = lean_ctor_get(v_impl_1065_, 0);
lean_dec(v_unused_1144_);
v___x_1134_ = v_impl_1065_;
v_isShared_1135_ = v_isSharedCheck_1139_;
goto v_resetjp_1133_;
}
else
{
lean_dec(v_impl_1065_);
v___x_1134_ = lean_box(0);
v_isShared_1135_ = v_isSharedCheck_1139_;
goto v_resetjp_1133_;
}
v_resetjp_1133_:
{
lean_object* v___x_1137_; 
if (v_isShared_1135_ == 0)
{
lean_ctor_set(v___x_1134_, 4, v___x_1132_);
lean_ctor_set(v___x_1134_, 3, v_l_1071_);
lean_ctor_set(v___x_1134_, 2, v_v_1070_);
lean_ctor_set(v___x_1134_, 1, v_k_1069_);
lean_ctor_set(v___x_1134_, 0, v___x_1128_);
v___x_1137_ = v___x_1134_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1138_, 1, v_k_1069_);
lean_ctor_set(v_reuseFailAlloc_1138_, 2, v_v_1070_);
lean_ctor_set(v_reuseFailAlloc_1138_, 3, v_l_1071_);
lean_ctor_set(v_reuseFailAlloc_1138_, 4, v___x_1132_);
v___x_1137_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
return v___x_1137_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1152_; lean_object* v___x_1153_; lean_object* v___x_1155_; 
v_size_1152_ = lean_ctor_get(v_impl_1065_, 0);
v___x_1153_ = lean_nat_add(v___x_1066_, v_size_1152_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_impl_1065_);
lean_ctor_set(v___x_1061_, 0, v___x_1153_);
v___x_1155_ = v___x_1061_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v___x_1153_);
lean_ctor_set(v_reuseFailAlloc_1156_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1156_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1156_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1156_, 4, v_impl_1065_);
v___x_1155_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
return v___x_1155_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1058_))
{
lean_object* v_l_1157_; 
v_l_1157_ = lean_ctor_get(v_l_1058_, 3);
if (!lean_is_scalar(v_l_1157_))
{
lean_object* v_r_1158_; 
lean_inc_ref(v_l_1157_);
v_r_1158_ = lean_ctor_get(v_l_1058_, 4);
lean_inc(v_r_1158_);
if (!lean_is_scalar(v_r_1158_))
{
lean_object* v_size_1159_; lean_object* v_k_1160_; lean_object* v_v_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1174_; 
v_size_1159_ = lean_ctor_get(v_l_1058_, 0);
v_k_1160_ = lean_ctor_get(v_l_1058_, 1);
v_v_1161_ = lean_ctor_get(v_l_1058_, 2);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; lean_object* v_unused_1176_; 
v_unused_1175_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1175_);
v_unused_1176_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1176_);
v___x_1163_ = v_l_1058_;
v_isShared_1164_ = v_isSharedCheck_1174_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_v_1161_);
lean_inc(v_k_1160_);
lean_inc(v_size_1159_);
lean_dec(v_l_1058_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1174_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v_size_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1169_; 
v_size_1165_ = lean_ctor_get(v_r_1158_, 0);
v___x_1166_ = lean_nat_add(v___x_1066_, v_size_1159_);
lean_dec(v_size_1159_);
v___x_1167_ = lean_nat_add(v___x_1066_, v_size_1165_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set(v___x_1163_, 4, v_impl_1065_);
lean_ctor_set(v___x_1163_, 3, v_r_1158_);
lean_ctor_set(v___x_1163_, 2, v_v_1057_);
lean_ctor_set(v___x_1163_, 1, v_k_1056_);
lean_ctor_set(v___x_1163_, 0, v___x_1167_);
v___x_1169_ = v___x_1163_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v_r_1158_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v_impl_1065_);
v___x_1169_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
lean_object* v___x_1171_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v___x_1169_);
lean_ctor_set(v___x_1061_, 3, v_l_1157_);
lean_ctor_set(v___x_1061_, 2, v_v_1161_);
lean_ctor_set(v___x_1061_, 1, v_k_1160_);
lean_ctor_set(v___x_1061_, 0, v___x_1166_);
v___x_1171_ = v___x_1061_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_k_1160_);
lean_ctor_set(v_reuseFailAlloc_1172_, 2, v_v_1161_);
lean_ctor_set(v_reuseFailAlloc_1172_, 3, v_l_1157_);
lean_ctor_set(v_reuseFailAlloc_1172_, 4, v___x_1169_);
v___x_1171_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
return v___x_1171_;
}
}
}
}
else
{
lean_object* v_k_1177_; lean_object* v_v_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1189_; 
v_k_1177_ = lean_ctor_get(v_l_1058_, 1);
v_v_1178_ = lean_ctor_get(v_l_1058_, 2);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1189_ == 0)
{
lean_object* v_unused_1190_; lean_object* v_unused_1191_; lean_object* v_unused_1192_; 
v_unused_1190_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1190_);
v_unused_1191_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1191_);
v_unused_1192_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1192_);
v___x_1180_ = v_l_1058_;
v_isShared_1181_ = v_isSharedCheck_1189_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_v_1178_);
lean_inc(v_k_1177_);
lean_dec(v_l_1058_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1189_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1182_; lean_object* v___x_1184_; 
v___x_1182_ = lean_unsigned_to_nat(3u);
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 3, v_r_1158_);
lean_ctor_set(v___x_1180_, 2, v_v_1057_);
lean_ctor_set(v___x_1180_, 1, v_k_1056_);
lean_ctor_set(v___x_1180_, 0, v___x_1066_);
v___x_1184_ = v___x_1180_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1188_, 3, v_r_1158_);
lean_ctor_set(v_reuseFailAlloc_1188_, 4, v_r_1158_);
v___x_1184_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
lean_object* v___x_1186_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v___x_1184_);
lean_ctor_set(v___x_1061_, 3, v_l_1157_);
lean_ctor_set(v___x_1061_, 2, v_v_1178_);
lean_ctor_set(v___x_1061_, 1, v_k_1177_);
lean_ctor_set(v___x_1061_, 0, v___x_1182_);
v___x_1186_ = v___x_1061_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1182_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_k_1177_);
lean_ctor_set(v_reuseFailAlloc_1187_, 2, v_v_1178_);
lean_ctor_set(v_reuseFailAlloc_1187_, 3, v_l_1157_);
lean_ctor_set(v_reuseFailAlloc_1187_, 4, v___x_1184_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
}
}
else
{
lean_object* v_r_1193_; 
v_r_1193_ = lean_ctor_get(v_l_1058_, 4);
lean_inc(v_r_1193_);
if (!lean_is_scalar(v_r_1193_))
{
lean_object* v_k_1194_; lean_object* v_v_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1218_; 
lean_inc(v_l_1157_);
v_k_1194_ = lean_ctor_get(v_l_1058_, 1);
v_v_1195_ = lean_ctor_get(v_l_1058_, 2);
v_isSharedCheck_1218_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1218_ == 0)
{
lean_object* v_unused_1219_; lean_object* v_unused_1220_; lean_object* v_unused_1221_; 
v_unused_1219_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1219_);
v_unused_1220_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1220_);
v_unused_1221_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1221_);
v___x_1197_ = v_l_1058_;
v_isShared_1198_ = v_isSharedCheck_1218_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_v_1195_);
lean_inc(v_k_1194_);
lean_dec(v_l_1058_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1218_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v_k_1199_; lean_object* v_v_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1214_; 
v_k_1199_ = lean_ctor_get(v_r_1193_, 1);
v_v_1200_ = lean_ctor_get(v_r_1193_, 2);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_r_1193_);
if (v_isSharedCheck_1214_ == 0)
{
lean_object* v_unused_1215_; lean_object* v_unused_1216_; lean_object* v_unused_1217_; 
v_unused_1215_ = lean_ctor_get(v_r_1193_, 4);
lean_dec(v_unused_1215_);
v_unused_1216_ = lean_ctor_get(v_r_1193_, 3);
lean_dec(v_unused_1216_);
v_unused_1217_ = lean_ctor_get(v_r_1193_, 0);
lean_dec(v_unused_1217_);
v___x_1202_ = v_r_1193_;
v_isShared_1203_ = v_isSharedCheck_1214_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_v_1200_);
lean_inc(v_k_1199_);
lean_dec(v_r_1193_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1214_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; lean_object* v___x_1206_; 
v___x_1204_ = lean_unsigned_to_nat(3u);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 4, v_l_1157_);
lean_ctor_set(v___x_1202_, 3, v_l_1157_);
lean_ctor_set(v___x_1202_, 2, v_v_1195_);
lean_ctor_set(v___x_1202_, 1, v_k_1194_);
lean_ctor_set(v___x_1202_, 0, v___x_1066_);
v___x_1206_ = v___x_1202_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v_k_1194_);
lean_ctor_set(v_reuseFailAlloc_1213_, 2, v_v_1195_);
lean_ctor_set(v_reuseFailAlloc_1213_, 3, v_l_1157_);
lean_ctor_set(v_reuseFailAlloc_1213_, 4, v_l_1157_);
v___x_1206_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1208_; 
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 4, v_l_1157_);
lean_ctor_set(v___x_1197_, 2, v_v_1057_);
lean_ctor_set(v___x_1197_, 1, v_k_1056_);
lean_ctor_set(v___x_1197_, 0, v___x_1066_);
v___x_1208_ = v___x_1197_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1212_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1212_, 3, v_l_1157_);
lean_ctor_set(v_reuseFailAlloc_1212_, 4, v_l_1157_);
v___x_1208_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___x_1210_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v___x_1208_);
lean_ctor_set(v___x_1061_, 3, v___x_1206_);
lean_ctor_set(v___x_1061_, 2, v_v_1200_);
lean_ctor_set(v___x_1061_, 1, v_k_1199_);
lean_ctor_set(v___x_1061_, 0, v___x_1204_);
v___x_1210_ = v___x_1061_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1204_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_k_1199_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_v_1200_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v___x_1206_);
lean_ctor_set(v_reuseFailAlloc_1211_, 4, v___x_1208_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
}
}
else
{
lean_object* v___x_1222_; lean_object* v___x_1224_; 
v___x_1222_ = lean_unsigned_to_nat(2u);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_r_1193_);
lean_ctor_set(v___x_1061_, 0, v___x_1222_);
v___x_1224_ = v___x_1061_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v___x_1222_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1225_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1225_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1225_, 4, v_r_1193_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
}
else
{
lean_object* v___x_1227_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_l_1058_);
lean_ctor_set(v___x_1061_, 0, v___x_1066_);
v___x_1227_ = v___x_1061_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1228_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1228_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1228_, 4, v_l_1058_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
}
else
{
lean_del_object(v___x_1061_);
lean_dec(v_v_1057_);
lean_dec(v_k_1056_);
if (!lean_is_scalar(v_l_1058_))
{
if (!lean_is_scalar(v_r_1059_))
{
lean_object* v_size_1229_; lean_object* v_k_1230_; lean_object* v_v_1231_; lean_object* v_l_1232_; lean_object* v_r_1233_; lean_object* v_size_1234_; lean_object* v_k_1235_; lean_object* v_v_1236_; lean_object* v_l_1237_; lean_object* v_r_1238_; lean_object* v___x_1239_; uint8_t v___x_1240_; 
v_size_1229_ = lean_ctor_get(v_l_1058_, 0);
v_k_1230_ = lean_ctor_get(v_l_1058_, 1);
v_v_1231_ = lean_ctor_get(v_l_1058_, 2);
v_l_1232_ = lean_ctor_get(v_l_1058_, 3);
v_r_1233_ = lean_ctor_get(v_l_1058_, 4);
lean_inc(v_r_1233_);
v_size_1234_ = lean_ctor_get(v_r_1059_, 0);
v_k_1235_ = lean_ctor_get(v_r_1059_, 1);
v_v_1236_ = lean_ctor_get(v_r_1059_, 2);
v_l_1237_ = lean_ctor_get(v_r_1059_, 3);
lean_inc(v_l_1237_);
v_r_1238_ = lean_ctor_get(v_r_1059_, 4);
v___x_1239_ = lean_unsigned_to_nat(1u);
v___x_1240_ = lean_nat_dec_lt(v_size_1229_, v_size_1234_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1376_; 
lean_inc(v_l_1232_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
v_isSharedCheck_1376_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1376_ == 0)
{
lean_object* v_unused_1377_; lean_object* v_unused_1378_; lean_object* v_unused_1379_; lean_object* v_unused_1380_; lean_object* v_unused_1381_; 
v_unused_1377_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1377_);
v_unused_1378_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1378_);
v_unused_1379_ = lean_ctor_get(v_l_1058_, 2);
lean_dec(v_unused_1379_);
v_unused_1380_ = lean_ctor_get(v_l_1058_, 1);
lean_dec(v_unused_1380_);
v_unused_1381_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1381_);
v___x_1242_ = v_l_1058_;
v_isShared_1243_ = v_isSharedCheck_1376_;
goto v_resetjp_1241_;
}
else
{
lean_dec(v_l_1058_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1376_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1244_; lean_object* v_tree_1245_; 
v___x_1244_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1230_, v_v_1231_, v_l_1232_, v_r_1233_);
v_tree_1245_ = lean_ctor_get(v___x_1244_, 2);
if (!lean_is_scalar(v_tree_1245_))
{
lean_object* v_k_1246_; lean_object* v_v_1247_; lean_object* v_size_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
lean_inc_ref(v_tree_1245_);
v_k_1246_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_k_1246_);
v_v_1247_ = lean_ctor_get(v___x_1244_, 1);
lean_inc(v_v_1247_);
lean_dec_ref(v___x_1244_);
v_size_1248_ = lean_ctor_get(v_tree_1245_, 0);
v___x_1249_ = lean_unsigned_to_nat(3u);
v___x_1250_ = lean_nat_mul(v___x_1249_, v_size_1248_);
v___x_1251_ = lean_nat_dec_lt(v___x_1250_, v_size_1234_);
lean_dec(v___x_1250_);
if (v___x_1251_ == 0)
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1255_; 
lean_dec(v_l_1237_);
v___x_1252_ = lean_nat_add(v___x_1239_, v_size_1248_);
v___x_1253_ = lean_nat_add(v___x_1252_, v_size_1234_);
lean_dec(v___x_1252_);
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v_r_1059_);
lean_ctor_set(v___x_1242_, 3, v_tree_1245_);
lean_ctor_set(v___x_1242_, 2, v_v_1247_);
lean_ctor_set(v___x_1242_, 1, v_k_1246_);
lean_ctor_set(v___x_1242_, 0, v___x_1253_);
v___x_1255_ = v___x_1242_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v___x_1253_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v_k_1246_);
lean_ctor_set(v_reuseFailAlloc_1256_, 2, v_v_1247_);
lean_ctor_set(v_reuseFailAlloc_1256_, 3, v_tree_1245_);
lean_ctor_set(v_reuseFailAlloc_1256_, 4, v_r_1059_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
else
{
lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1311_; 
lean_inc(v_r_1238_);
lean_inc(v_v_1236_);
lean_inc(v_k_1235_);
lean_inc(v_size_1234_);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1311_ == 0)
{
lean_object* v_unused_1312_; lean_object* v_unused_1313_; lean_object* v_unused_1314_; lean_object* v_unused_1315_; lean_object* v_unused_1316_; 
v_unused_1312_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1312_);
v_unused_1313_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1313_);
v_unused_1314_ = lean_ctor_get(v_r_1059_, 2);
lean_dec(v_unused_1314_);
v_unused_1315_ = lean_ctor_get(v_r_1059_, 1);
lean_dec(v_unused_1315_);
v_unused_1316_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1316_);
v___x_1258_ = v_r_1059_;
v_isShared_1259_ = v_isSharedCheck_1311_;
goto v_resetjp_1257_;
}
else
{
lean_dec(v_r_1059_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1311_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v_size_1260_; lean_object* v_k_1261_; lean_object* v_v_1262_; lean_object* v_l_1263_; lean_object* v_r_1264_; lean_object* v_size_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v_size_1260_ = lean_ctor_get(v_l_1237_, 0);
v_k_1261_ = lean_ctor_get(v_l_1237_, 1);
v_v_1262_ = lean_ctor_get(v_l_1237_, 2);
v_l_1263_ = lean_ctor_get(v_l_1237_, 3);
v_r_1264_ = lean_ctor_get(v_l_1237_, 4);
v_size_1265_ = lean_ctor_get(v_r_1238_, 0);
v___x_1266_ = lean_unsigned_to_nat(2u);
v___x_1267_ = lean_nat_mul(v___x_1266_, v_size_1265_);
v___x_1268_ = lean_nat_dec_lt(v_size_1260_, v___x_1267_);
lean_dec(v___x_1267_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1296_; 
lean_inc(v_r_1264_);
lean_inc(v_l_1263_);
lean_inc(v_v_1262_);
lean_inc(v_k_1261_);
v_isSharedCheck_1296_ = !lean_is_exclusive(v_l_1237_);
if (v_isSharedCheck_1296_ == 0)
{
lean_object* v_unused_1297_; lean_object* v_unused_1298_; lean_object* v_unused_1299_; lean_object* v_unused_1300_; lean_object* v_unused_1301_; 
v_unused_1297_ = lean_ctor_get(v_l_1237_, 4);
lean_dec(v_unused_1297_);
v_unused_1298_ = lean_ctor_get(v_l_1237_, 3);
lean_dec(v_unused_1298_);
v_unused_1299_ = lean_ctor_get(v_l_1237_, 2);
lean_dec(v_unused_1299_);
v_unused_1300_ = lean_ctor_get(v_l_1237_, 1);
lean_dec(v_unused_1300_);
v_unused_1301_ = lean_ctor_get(v_l_1237_, 0);
lean_dec(v_unused_1301_);
v___x_1270_ = v_l_1237_;
v_isShared_1271_ = v_isSharedCheck_1296_;
goto v_resetjp_1269_;
}
else
{
lean_dec(v_l_1237_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1296_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1286_; 
v___x_1272_ = lean_nat_add(v___x_1239_, v_size_1248_);
v___x_1273_ = lean_nat_add(v___x_1272_, v_size_1234_);
lean_dec(v_size_1234_);
if (!lean_is_scalar(v_l_1263_))
{
lean_object* v_size_1294_; 
v_size_1294_ = lean_ctor_get(v_l_1263_, 0);
lean_inc(v_size_1294_);
v___y_1286_ = v_size_1294_;
goto v___jp_1285_;
}
else
{
lean_object* v___x_1295_; 
v___x_1295_ = lean_unsigned_to_nat(0u);
v___y_1286_ = v___x_1295_;
goto v___jp_1285_;
}
v___jp_1274_:
{
lean_object* v___x_1278_; lean_object* v___x_1280_; 
v___x_1278_ = lean_nat_add(v___y_1275_, v___y_1277_);
lean_dec(v___y_1277_);
lean_dec(v___y_1275_);
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 4, v_r_1238_);
lean_ctor_set(v___x_1270_, 3, v_r_1264_);
lean_ctor_set(v___x_1270_, 2, v_v_1236_);
lean_ctor_set(v___x_1270_, 1, v_k_1235_);
lean_ctor_set(v___x_1270_, 0, v___x_1278_);
v___x_1280_ = v___x_1270_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1278_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1284_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1284_, 3, v_r_1264_);
lean_ctor_set(v_reuseFailAlloc_1284_, 4, v_r_1238_);
v___x_1280_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1282_; 
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 4, v___x_1280_);
lean_ctor_set(v___x_1258_, 3, v___y_1276_);
lean_ctor_set(v___x_1258_, 2, v_v_1262_);
lean_ctor_set(v___x_1258_, 1, v_k_1261_);
lean_ctor_set(v___x_1258_, 0, v___x_1273_);
v___x_1282_ = v___x_1258_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_k_1261_);
lean_ctor_set(v_reuseFailAlloc_1283_, 2, v_v_1262_);
lean_ctor_set(v_reuseFailAlloc_1283_, 3, v___y_1276_);
lean_ctor_set(v_reuseFailAlloc_1283_, 4, v___x_1280_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
v___jp_1285_:
{
lean_object* v___x_1287_; lean_object* v___x_1289_; 
v___x_1287_ = lean_nat_add(v___x_1272_, v___y_1286_);
lean_dec(v___y_1286_);
lean_dec(v___x_1272_);
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v_l_1263_);
lean_ctor_set(v___x_1242_, 3, v_tree_1245_);
lean_ctor_set(v___x_1242_, 2, v_v_1247_);
lean_ctor_set(v___x_1242_, 1, v_k_1246_);
lean_ctor_set(v___x_1242_, 0, v___x_1287_);
v___x_1289_ = v___x_1242_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1293_, 1, v_k_1246_);
lean_ctor_set(v_reuseFailAlloc_1293_, 2, v_v_1247_);
lean_ctor_set(v_reuseFailAlloc_1293_, 3, v_tree_1245_);
lean_ctor_set(v_reuseFailAlloc_1293_, 4, v_l_1263_);
v___x_1289_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_nat_add(v___x_1239_, v_size_1265_);
if (!lean_is_scalar(v_r_1264_))
{
lean_object* v_size_1291_; 
v_size_1291_ = lean_ctor_get(v_r_1264_, 0);
lean_inc(v_size_1291_);
v___y_1275_ = v___x_1290_;
v___y_1276_ = v___x_1289_;
v___y_1277_ = v_size_1291_;
goto v___jp_1274_;
}
else
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_unsigned_to_nat(0u);
v___y_1275_ = v___x_1290_;
v___y_1276_ = v___x_1289_;
v___y_1277_ = v___x_1292_;
goto v___jp_1274_;
}
}
}
}
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1302_ = lean_nat_add(v___x_1239_, v_size_1248_);
v___x_1303_ = lean_nat_add(v___x_1302_, v_size_1234_);
lean_dec(v_size_1234_);
v___x_1304_ = lean_nat_add(v___x_1302_, v_size_1260_);
lean_dec(v___x_1302_);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 4, v_l_1237_);
lean_ctor_set(v___x_1258_, 3, v_tree_1245_);
lean_ctor_set(v___x_1258_, 2, v_v_1247_);
lean_ctor_set(v___x_1258_, 1, v_k_1246_);
lean_ctor_set(v___x_1258_, 0, v___x_1304_);
v___x_1306_ = v___x_1258_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v_k_1246_);
lean_ctor_set(v_reuseFailAlloc_1310_, 2, v_v_1247_);
lean_ctor_set(v_reuseFailAlloc_1310_, 3, v_tree_1245_);
lean_ctor_set(v_reuseFailAlloc_1310_, 4, v_l_1237_);
v___x_1306_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1308_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v_r_1238_);
lean_ctor_set(v___x_1242_, 3, v___x_1306_);
lean_ctor_set(v___x_1242_, 2, v_v_1236_);
lean_ctor_set(v___x_1242_, 1, v_k_1235_);
lean_ctor_set(v___x_1242_, 0, v___x_1303_);
v___x_1308_ = v___x_1242_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v___x_1303_);
lean_ctor_set(v_reuseFailAlloc_1309_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1309_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1309_, 3, v___x_1306_);
lean_ctor_set(v_reuseFailAlloc_1309_, 4, v_r_1238_);
v___x_1308_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
return v___x_1308_;
}
}
}
}
}
}
else
{
lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1370_; 
lean_inc(v_r_1238_);
lean_inc(v_v_1236_);
lean_inc(v_k_1235_);
lean_inc(v_size_1234_);
v_isSharedCheck_1370_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1370_ == 0)
{
lean_object* v_unused_1371_; lean_object* v_unused_1372_; lean_object* v_unused_1373_; lean_object* v_unused_1374_; lean_object* v_unused_1375_; 
v_unused_1371_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1371_);
v_unused_1372_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1372_);
v_unused_1373_ = lean_ctor_get(v_r_1059_, 2);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v_r_1059_, 1);
lean_dec(v_unused_1374_);
v_unused_1375_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1375_);
v___x_1318_ = v_r_1059_;
v_isShared_1319_ = v_isSharedCheck_1370_;
goto v_resetjp_1317_;
}
else
{
lean_dec(v_r_1059_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1370_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
if (!lean_is_scalar(v_l_1237_))
{
if (!lean_is_scalar(v_r_1238_))
{
lean_object* v_k_1320_; lean_object* v_v_1321_; lean_object* v_size_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1326_; 
lean_inc(v_tree_1245_);
v_k_1320_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_k_1320_);
v_v_1321_ = lean_ctor_get(v___x_1244_, 1);
lean_inc(v_v_1321_);
lean_dec_ref(v___x_1244_);
v_size_1322_ = lean_ctor_get(v_l_1237_, 0);
v___x_1323_ = lean_nat_add(v___x_1239_, v_size_1234_);
lean_dec(v_size_1234_);
v___x_1324_ = lean_nat_add(v___x_1239_, v_size_1322_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_l_1237_);
lean_ctor_set(v___x_1318_, 3, v_tree_1245_);
lean_ctor_set(v___x_1318_, 2, v_v_1321_);
lean_ctor_set(v___x_1318_, 1, v_k_1320_);
lean_ctor_set(v___x_1318_, 0, v___x_1324_);
v___x_1326_ = v___x_1318_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v___x_1324_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v_k_1320_);
lean_ctor_set(v_reuseFailAlloc_1330_, 2, v_v_1321_);
lean_ctor_set(v_reuseFailAlloc_1330_, 3, v_tree_1245_);
lean_ctor_set(v_reuseFailAlloc_1330_, 4, v_l_1237_);
v___x_1326_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1328_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v_r_1238_);
lean_ctor_set(v___x_1242_, 3, v___x_1326_);
lean_ctor_set(v___x_1242_, 2, v_v_1236_);
lean_ctor_set(v___x_1242_, 1, v_k_1235_);
lean_ctor_set(v___x_1242_, 0, v___x_1323_);
v___x_1328_ = v___x_1242_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1323_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1329_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1329_, 3, v___x_1326_);
lean_ctor_set(v_reuseFailAlloc_1329_, 4, v_r_1238_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
return v___x_1328_;
}
}
}
else
{
lean_object* v_k_1331_; lean_object* v_v_1332_; lean_object* v_k_1333_; lean_object* v_v_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1348_; 
lean_dec(v_size_1234_);
v_k_1331_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_k_1331_);
v_v_1332_ = lean_ctor_get(v___x_1244_, 1);
lean_inc(v_v_1332_);
lean_dec_ref(v___x_1244_);
v_k_1333_ = lean_ctor_get(v_l_1237_, 1);
v_v_1334_ = lean_ctor_get(v_l_1237_, 2);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_l_1237_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; lean_object* v_unused_1350_; lean_object* v_unused_1351_; 
v_unused_1349_ = lean_ctor_get(v_l_1237_, 4);
lean_dec(v_unused_1349_);
v_unused_1350_ = lean_ctor_get(v_l_1237_, 3);
lean_dec(v_unused_1350_);
v_unused_1351_ = lean_ctor_get(v_l_1237_, 0);
lean_dec(v_unused_1351_);
v___x_1336_ = v_l_1237_;
v_isShared_1337_ = v_isSharedCheck_1348_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_v_1334_);
lean_inc(v_k_1333_);
lean_dec(v_l_1237_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1348_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1338_; lean_object* v___x_1340_; 
v___x_1338_ = lean_unsigned_to_nat(3u);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 4, v_r_1238_);
lean_ctor_set(v___x_1336_, 3, v_r_1238_);
lean_ctor_set(v___x_1336_, 2, v_v_1332_);
lean_ctor_set(v___x_1336_, 1, v_k_1331_);
lean_ctor_set(v___x_1336_, 0, v___x_1239_);
v___x_1340_ = v___x_1336_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_k_1331_);
lean_ctor_set(v_reuseFailAlloc_1347_, 2, v_v_1332_);
lean_ctor_set(v_reuseFailAlloc_1347_, 3, v_r_1238_);
lean_ctor_set(v_reuseFailAlloc_1347_, 4, v_r_1238_);
v___x_1340_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1342_; 
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 3, v_r_1238_);
lean_ctor_set(v___x_1318_, 0, v___x_1239_);
v___x_1342_ = v___x_1318_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v_r_1238_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v_r_1238_);
v___x_1342_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1344_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v___x_1342_);
lean_ctor_set(v___x_1242_, 3, v___x_1340_);
lean_ctor_set(v___x_1242_, 2, v_v_1334_);
lean_ctor_set(v___x_1242_, 1, v_k_1333_);
lean_ctor_set(v___x_1242_, 0, v___x_1338_);
v___x_1344_ = v___x_1242_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1338_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v_k_1333_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v_v_1334_);
lean_ctor_set(v_reuseFailAlloc_1345_, 3, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1345_, 4, v___x_1342_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1238_))
{
lean_object* v_k_1352_; lean_object* v_v_1353_; lean_object* v___x_1354_; lean_object* v___x_1356_; 
lean_dec(v_size_1234_);
v_k_1352_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_k_1352_);
v_v_1353_ = lean_ctor_get(v___x_1244_, 1);
lean_inc(v_v_1353_);
lean_dec_ref(v___x_1244_);
v___x_1354_ = lean_unsigned_to_nat(3u);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 4, v_l_1237_);
lean_ctor_set(v___x_1318_, 2, v_v_1353_);
lean_ctor_set(v___x_1318_, 1, v_k_1352_);
lean_ctor_set(v___x_1318_, 0, v___x_1239_);
v___x_1356_ = v___x_1318_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v_k_1352_);
lean_ctor_set(v_reuseFailAlloc_1360_, 2, v_v_1353_);
lean_ctor_set(v_reuseFailAlloc_1360_, 3, v_l_1237_);
lean_ctor_set(v_reuseFailAlloc_1360_, 4, v_l_1237_);
v___x_1356_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1358_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v_r_1238_);
lean_ctor_set(v___x_1242_, 3, v___x_1356_);
lean_ctor_set(v___x_1242_, 2, v_v_1236_);
lean_ctor_set(v___x_1242_, 1, v_k_1235_);
lean_ctor_set(v___x_1242_, 0, v___x_1354_);
v___x_1358_ = v___x_1242_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v___x_1354_);
lean_ctor_set(v_reuseFailAlloc_1359_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1359_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1359_, 3, v___x_1356_);
lean_ctor_set(v_reuseFailAlloc_1359_, 4, v_r_1238_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
}
else
{
lean_object* v_k_1361_; lean_object* v_v_1362_; lean_object* v___x_1364_; 
v_k_1361_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_k_1361_);
v_v_1362_ = lean_ctor_get(v___x_1244_, 1);
lean_inc(v_v_1362_);
lean_dec_ref(v___x_1244_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 3, v_r_1238_);
v___x_1364_ = v___x_1318_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_size_1234_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_k_1235_);
lean_ctor_set(v_reuseFailAlloc_1369_, 2, v_v_1236_);
lean_ctor_set(v_reuseFailAlloc_1369_, 3, v_r_1238_);
lean_ctor_set(v_reuseFailAlloc_1369_, 4, v_r_1238_);
v___x_1364_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1365_; lean_object* v___x_1367_; 
v___x_1365_ = lean_unsigned_to_nat(2u);
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 4, v___x_1364_);
lean_ctor_set(v___x_1242_, 3, v_r_1238_);
lean_ctor_set(v___x_1242_, 2, v_v_1362_);
lean_ctor_set(v___x_1242_, 1, v_k_1361_);
lean_ctor_set(v___x_1242_, 0, v___x_1365_);
v___x_1367_ = v___x_1242_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v___x_1365_);
lean_ctor_set(v_reuseFailAlloc_1368_, 1, v_k_1361_);
lean_ctor_set(v_reuseFailAlloc_1368_, 2, v_v_1362_);
lean_ctor_set(v_reuseFailAlloc_1368_, 3, v_r_1238_);
lean_ctor_set(v_reuseFailAlloc_1368_, 4, v___x_1364_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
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
lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1534_; 
lean_inc(v_r_1238_);
lean_inc(v_v_1236_);
lean_inc(v_k_1235_);
v_isSharedCheck_1534_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1534_ == 0)
{
lean_object* v_unused_1535_; lean_object* v_unused_1536_; lean_object* v_unused_1537_; lean_object* v_unused_1538_; lean_object* v_unused_1539_; 
v_unused_1535_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1535_);
v_unused_1536_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1536_);
v_unused_1537_ = lean_ctor_get(v_r_1059_, 2);
lean_dec(v_unused_1537_);
v_unused_1538_ = lean_ctor_get(v_r_1059_, 1);
lean_dec(v_unused_1538_);
v_unused_1539_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1539_);
v___x_1383_ = v_r_1059_;
v_isShared_1384_ = v_isSharedCheck_1534_;
goto v_resetjp_1382_;
}
else
{
lean_dec(v_r_1059_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1534_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1385_; lean_object* v_tree_1386_; 
v___x_1385_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1235_, v_v_1236_, v_l_1237_, v_r_1238_);
v_tree_1386_ = lean_ctor_get(v___x_1385_, 2);
lean_inc(v_tree_1386_);
if (!lean_is_scalar(v_tree_1386_))
{
lean_object* v_k_1387_; lean_object* v_v_1388_; lean_object* v_size_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v_k_1387_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_k_1387_);
v_v_1388_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_v_1388_);
lean_dec_ref(v___x_1385_);
v_size_1389_ = lean_ctor_get(v_tree_1386_, 0);
v___x_1390_ = lean_unsigned_to_nat(3u);
v___x_1391_ = lean_nat_mul(v___x_1390_, v_size_1389_);
v___x_1392_ = lean_nat_dec_lt(v___x_1391_, v_size_1229_);
lean_dec(v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1396_; 
lean_dec(v_r_1233_);
v___x_1393_ = lean_nat_add(v___x_1239_, v_size_1229_);
v___x_1394_ = lean_nat_add(v___x_1393_, v_size_1389_);
lean_dec(v___x_1393_);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_tree_1386_);
lean_ctor_set(v___x_1383_, 3, v_l_1058_);
lean_ctor_set(v___x_1383_, 2, v_v_1388_);
lean_ctor_set(v___x_1383_, 1, v_k_1387_);
lean_ctor_set(v___x_1383_, 0, v___x_1394_);
v___x_1396_ = v___x_1383_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1394_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_k_1387_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_v_1388_);
lean_ctor_set(v_reuseFailAlloc_1397_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1397_, 4, v_tree_1386_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
return v___x_1396_;
}
}
else
{
lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1463_; 
lean_inc(v_l_1232_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
lean_inc(v_size_1229_);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; lean_object* v_unused_1465_; lean_object* v_unused_1466_; lean_object* v_unused_1467_; lean_object* v_unused_1468_; 
v_unused_1464_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v_l_1058_, 2);
lean_dec(v_unused_1466_);
v_unused_1467_ = lean_ctor_get(v_l_1058_, 1);
lean_dec(v_unused_1467_);
v_unused_1468_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1468_);
v___x_1399_ = v_l_1058_;
v_isShared_1400_ = v_isSharedCheck_1463_;
goto v_resetjp_1398_;
}
else
{
lean_dec(v_l_1058_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1463_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_size_1401_; lean_object* v_size_1402_; lean_object* v_k_1403_; lean_object* v_v_1404_; lean_object* v_l_1405_; lean_object* v_r_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_size_1401_ = lean_ctor_get(v_l_1232_, 0);
v_size_1402_ = lean_ctor_get(v_r_1233_, 0);
v_k_1403_ = lean_ctor_get(v_r_1233_, 1);
v_v_1404_ = lean_ctor_get(v_r_1233_, 2);
v_l_1405_ = lean_ctor_get(v_r_1233_, 3);
v_r_1406_ = lean_ctor_get(v_r_1233_, 4);
v___x_1407_ = lean_unsigned_to_nat(2u);
v___x_1408_ = lean_nat_mul(v___x_1407_, v_size_1401_);
v___x_1409_ = lean_nat_dec_lt(v_size_1402_, v___x_1408_);
lean_dec(v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1447_; 
lean_inc(v_r_1406_);
lean_inc(v_l_1405_);
lean_inc(v_v_1404_);
lean_inc(v_k_1403_);
lean_del_object(v___x_1399_);
v_isSharedCheck_1447_ = !lean_is_exclusive(v_r_1233_);
if (v_isSharedCheck_1447_ == 0)
{
lean_object* v_unused_1448_; lean_object* v_unused_1449_; lean_object* v_unused_1450_; lean_object* v_unused_1451_; lean_object* v_unused_1452_; 
v_unused_1448_ = lean_ctor_get(v_r_1233_, 4);
lean_dec(v_unused_1448_);
v_unused_1449_ = lean_ctor_get(v_r_1233_, 3);
lean_dec(v_unused_1449_);
v_unused_1450_ = lean_ctor_get(v_r_1233_, 2);
lean_dec(v_unused_1450_);
v_unused_1451_ = lean_ctor_get(v_r_1233_, 1);
lean_dec(v_unused_1451_);
v_unused_1452_ = lean_ctor_get(v_r_1233_, 0);
lean_dec(v_unused_1452_);
v___x_1411_ = v_r_1233_;
v_isShared_1412_ = v_isSharedCheck_1447_;
goto v_resetjp_1410_;
}
else
{
lean_dec(v_r_1233_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1447_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___x_1435_; lean_object* v___y_1437_; 
v___x_1413_ = lean_nat_add(v___x_1239_, v_size_1229_);
lean_dec(v_size_1229_);
v___x_1414_ = lean_nat_add(v___x_1413_, v_size_1389_);
lean_dec(v___x_1413_);
v___x_1435_ = lean_nat_add(v___x_1239_, v_size_1401_);
if (!lean_is_scalar(v_l_1405_))
{
lean_object* v_size_1445_; 
v_size_1445_ = lean_ctor_get(v_l_1405_, 0);
lean_inc(v_size_1445_);
v___y_1437_ = v_size_1445_;
goto v___jp_1436_;
}
else
{
lean_object* v___x_1446_; 
v___x_1446_ = lean_unsigned_to_nat(0u);
v___y_1437_ = v___x_1446_;
goto v___jp_1436_;
}
v___jp_1415_:
{
lean_object* v___x_1419_; lean_object* v___x_1421_; 
v___x_1419_ = lean_nat_add(v___y_1416_, v___y_1418_);
lean_dec(v___y_1418_);
lean_dec(v___y_1416_);
lean_inc_ref(v_tree_1386_);
if (v_isShared_1412_ == 0)
{
lean_ctor_set(v___x_1411_, 4, v_tree_1386_);
lean_ctor_set(v___x_1411_, 3, v_r_1406_);
lean_ctor_set(v___x_1411_, 2, v_v_1388_);
lean_ctor_set(v___x_1411_, 1, v_k_1387_);
lean_ctor_set(v___x_1411_, 0, v___x_1419_);
v___x_1421_ = v___x_1411_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_k_1387_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_v_1388_);
lean_ctor_set(v_reuseFailAlloc_1434_, 3, v_r_1406_);
lean_ctor_set(v_reuseFailAlloc_1434_, 4, v_tree_1386_);
v___x_1421_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1428_; 
v_isSharedCheck_1428_ = !lean_is_exclusive(v_tree_1386_);
if (v_isSharedCheck_1428_ == 0)
{
lean_object* v_unused_1429_; lean_object* v_unused_1430_; lean_object* v_unused_1431_; lean_object* v_unused_1432_; lean_object* v_unused_1433_; 
v_unused_1429_ = lean_ctor_get(v_tree_1386_, 4);
lean_dec(v_unused_1429_);
v_unused_1430_ = lean_ctor_get(v_tree_1386_, 3);
lean_dec(v_unused_1430_);
v_unused_1431_ = lean_ctor_get(v_tree_1386_, 2);
lean_dec(v_unused_1431_);
v_unused_1432_ = lean_ctor_get(v_tree_1386_, 1);
lean_dec(v_unused_1432_);
v_unused_1433_ = lean_ctor_get(v_tree_1386_, 0);
lean_dec(v_unused_1433_);
v___x_1423_ = v_tree_1386_;
v_isShared_1424_ = v_isSharedCheck_1428_;
goto v_resetjp_1422_;
}
else
{
lean_dec(v_tree_1386_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1428_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1426_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 4, v___x_1421_);
lean_ctor_set(v___x_1423_, 3, v___y_1417_);
lean_ctor_set(v___x_1423_, 2, v_v_1404_);
lean_ctor_set(v___x_1423_, 1, v_k_1403_);
lean_ctor_set(v___x_1423_, 0, v___x_1414_);
v___x_1426_ = v___x_1423_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v_k_1403_);
lean_ctor_set(v_reuseFailAlloc_1427_, 2, v_v_1404_);
lean_ctor_set(v_reuseFailAlloc_1427_, 3, v___y_1417_);
lean_ctor_set(v_reuseFailAlloc_1427_, 4, v___x_1421_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
}
v___jp_1436_:
{
lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1438_ = lean_nat_add(v___x_1435_, v___y_1437_);
lean_dec(v___y_1437_);
lean_dec(v___x_1435_);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_l_1405_);
lean_ctor_set(v___x_1383_, 3, v_l_1232_);
lean_ctor_set(v___x_1383_, 2, v_v_1231_);
lean_ctor_set(v___x_1383_, 1, v_k_1230_);
lean_ctor_set(v___x_1383_, 0, v___x_1438_);
v___x_1440_ = v___x_1383_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v_l_1405_);
v___x_1440_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_nat_add(v___x_1239_, v_size_1389_);
if (!lean_is_scalar(v_r_1406_))
{
lean_object* v_size_1442_; 
v_size_1442_ = lean_ctor_get(v_r_1406_, 0);
lean_inc(v_size_1442_);
v___y_1416_ = v___x_1441_;
v___y_1417_ = v___x_1440_;
v___y_1418_ = v_size_1442_;
goto v___jp_1415_;
}
else
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_unsigned_to_nat(0u);
v___y_1416_ = v___x_1441_;
v___y_1417_ = v___x_1440_;
v___y_1418_ = v___x_1443_;
goto v___jp_1415_;
}
}
}
}
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1458_; 
v___x_1453_ = lean_nat_add(v___x_1239_, v_size_1229_);
lean_dec(v_size_1229_);
v___x_1454_ = lean_nat_add(v___x_1453_, v_size_1389_);
lean_dec(v___x_1453_);
v___x_1455_ = lean_nat_add(v___x_1239_, v_size_1389_);
v___x_1456_ = lean_nat_add(v___x_1455_, v_size_1402_);
lean_dec(v___x_1455_);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_tree_1386_);
lean_ctor_set(v___x_1383_, 3, v_r_1233_);
lean_ctor_set(v___x_1383_, 2, v_v_1388_);
lean_ctor_set(v___x_1383_, 1, v_k_1387_);
lean_ctor_set(v___x_1383_, 0, v___x_1456_);
v___x_1458_ = v___x_1383_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1456_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_k_1387_);
lean_ctor_set(v_reuseFailAlloc_1462_, 2, v_v_1388_);
lean_ctor_set(v_reuseFailAlloc_1462_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1462_, 4, v_tree_1386_);
v___x_1458_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
lean_object* v___x_1460_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v___x_1458_);
lean_ctor_set(v___x_1399_, 0, v___x_1454_);
v___x_1460_ = v___x_1399_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1454_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1461_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1461_, 4, v___x_1458_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1232_))
{
lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1492_; 
lean_inc_ref(v_l_1232_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
lean_inc(v_size_1229_);
v_isSharedCheck_1492_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; lean_object* v_unused_1494_; lean_object* v_unused_1495_; lean_object* v_unused_1496_; lean_object* v_unused_1497_; 
v_unused_1493_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_l_1058_, 2);
lean_dec(v_unused_1495_);
v_unused_1496_ = lean_ctor_get(v_l_1058_, 1);
lean_dec(v_unused_1496_);
v_unused_1497_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1497_);
v___x_1470_ = v_l_1058_;
v_isShared_1471_ = v_isSharedCheck_1492_;
goto v_resetjp_1469_;
}
else
{
lean_dec(v_l_1058_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1492_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
if (!lean_is_scalar(v_r_1233_))
{
lean_object* v_k_1472_; lean_object* v_v_1473_; lean_object* v_size_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1478_; 
v_k_1472_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_k_1472_);
v_v_1473_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_v_1473_);
lean_dec_ref(v___x_1385_);
v_size_1474_ = lean_ctor_get(v_r_1233_, 0);
v___x_1475_ = lean_nat_add(v___x_1239_, v_size_1229_);
lean_dec(v_size_1229_);
v___x_1476_ = lean_nat_add(v___x_1239_, v_size_1474_);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_tree_1386_);
lean_ctor_set(v___x_1383_, 3, v_r_1233_);
lean_ctor_set(v___x_1383_, 2, v_v_1473_);
lean_ctor_set(v___x_1383_, 1, v_k_1472_);
lean_ctor_set(v___x_1383_, 0, v___x_1476_);
v___x_1478_ = v___x_1383_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1476_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_k_1472_);
lean_ctor_set(v_reuseFailAlloc_1482_, 2, v_v_1473_);
lean_ctor_set(v_reuseFailAlloc_1482_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1482_, 4, v_tree_1386_);
v___x_1478_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
lean_object* v___x_1480_; 
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 4, v___x_1478_);
lean_ctor_set(v___x_1470_, 0, v___x_1475_);
v___x_1480_ = v___x_1470_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v___x_1475_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1481_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1481_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1481_, 4, v___x_1478_);
v___x_1480_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
return v___x_1480_;
}
}
}
else
{
lean_object* v_k_1483_; lean_object* v_v_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
lean_dec(v_size_1229_);
v_k_1483_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_k_1483_);
v_v_1484_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_v_1484_);
lean_dec_ref(v___x_1385_);
v___x_1485_ = lean_unsigned_to_nat(3u);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_r_1233_);
lean_ctor_set(v___x_1383_, 3, v_r_1233_);
lean_ctor_set(v___x_1383_, 2, v_v_1484_);
lean_ctor_set(v___x_1383_, 1, v_k_1483_);
lean_ctor_set(v___x_1383_, 0, v___x_1239_);
v___x_1487_ = v___x_1383_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v_k_1483_);
lean_ctor_set(v_reuseFailAlloc_1491_, 2, v_v_1484_);
lean_ctor_set(v_reuseFailAlloc_1491_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1491_, 4, v_r_1233_);
v___x_1487_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
lean_object* v___x_1489_; 
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 4, v___x_1487_);
lean_ctor_set(v___x_1470_, 0, v___x_1485_);
v___x_1489_ = v___x_1470_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1485_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1490_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1490_, 4, v___x_1487_);
v___x_1489_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
return v___x_1489_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1233_))
{
lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1522_; 
lean_inc(v_l_1232_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
v_isSharedCheck_1522_ = !lean_is_exclusive(v_l_1058_);
if (v_isSharedCheck_1522_ == 0)
{
lean_object* v_unused_1523_; lean_object* v_unused_1524_; lean_object* v_unused_1525_; lean_object* v_unused_1526_; lean_object* v_unused_1527_; 
v_unused_1523_ = lean_ctor_get(v_l_1058_, 4);
lean_dec(v_unused_1523_);
v_unused_1524_ = lean_ctor_get(v_l_1058_, 3);
lean_dec(v_unused_1524_);
v_unused_1525_ = lean_ctor_get(v_l_1058_, 2);
lean_dec(v_unused_1525_);
v_unused_1526_ = lean_ctor_get(v_l_1058_, 1);
lean_dec(v_unused_1526_);
v_unused_1527_ = lean_ctor_get(v_l_1058_, 0);
lean_dec(v_unused_1527_);
v___x_1499_ = v_l_1058_;
v_isShared_1500_ = v_isSharedCheck_1522_;
goto v_resetjp_1498_;
}
else
{
lean_dec(v_l_1058_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1522_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v_k_1501_; lean_object* v_v_1502_; lean_object* v_k_1503_; lean_object* v_v_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1518_; 
v_k_1501_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_k_1501_);
v_v_1502_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_v_1502_);
lean_dec_ref(v___x_1385_);
v_k_1503_ = lean_ctor_get(v_r_1233_, 1);
v_v_1504_ = lean_ctor_get(v_r_1233_, 2);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_r_1233_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; lean_object* v_unused_1520_; lean_object* v_unused_1521_; 
v_unused_1519_ = lean_ctor_get(v_r_1233_, 4);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_r_1233_, 3);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_r_1233_, 0);
lean_dec(v_unused_1521_);
v___x_1506_ = v_r_1233_;
v_isShared_1507_ = v_isSharedCheck_1518_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_v_1504_);
lean_inc(v_k_1503_);
lean_dec(v_r_1233_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1518_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
lean_object* v___x_1508_; lean_object* v___x_1510_; 
v___x_1508_ = lean_unsigned_to_nat(3u);
if (v_isShared_1507_ == 0)
{
lean_ctor_set(v___x_1506_, 4, v_l_1232_);
lean_ctor_set(v___x_1506_, 3, v_l_1232_);
lean_ctor_set(v___x_1506_, 2, v_v_1231_);
lean_ctor_set(v___x_1506_, 1, v_k_1230_);
lean_ctor_set(v___x_1506_, 0, v___x_1239_);
v___x_1510_ = v___x_1506_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_l_1232_);
v___x_1510_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
lean_object* v___x_1512_; 
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_l_1232_);
lean_ctor_set(v___x_1383_, 3, v_l_1232_);
lean_ctor_set(v___x_1383_, 2, v_v_1502_);
lean_ctor_set(v___x_1383_, 1, v_k_1501_);
lean_ctor_set(v___x_1383_, 0, v___x_1239_);
v___x_1512_ = v___x_1383_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_k_1501_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v_v_1502_);
lean_ctor_set(v_reuseFailAlloc_1516_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1516_, 4, v_l_1232_);
v___x_1512_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
lean_object* v___x_1514_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v___x_1512_);
lean_ctor_set(v___x_1499_, 3, v___x_1510_);
lean_ctor_set(v___x_1499_, 2, v_v_1504_);
lean_ctor_set(v___x_1499_, 1, v_k_1503_);
lean_ctor_set(v___x_1499_, 0, v___x_1508_);
v___x_1514_ = v___x_1499_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1508_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v_k_1503_);
lean_ctor_set(v_reuseFailAlloc_1515_, 2, v_v_1504_);
lean_ctor_set(v_reuseFailAlloc_1515_, 3, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1515_, 4, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
}
}
}
else
{
lean_object* v_k_1528_; lean_object* v_v_1529_; lean_object* v___x_1530_; lean_object* v___x_1532_; 
v_k_1528_ = lean_ctor_get(v___x_1385_, 0);
lean_inc(v_k_1528_);
v_v_1529_ = lean_ctor_get(v___x_1385_, 1);
lean_inc(v_v_1529_);
lean_dec_ref(v___x_1385_);
v___x_1530_ = lean_unsigned_to_nat(2u);
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 4, v_r_1233_);
lean_ctor_set(v___x_1383_, 3, v_l_1058_);
lean_ctor_set(v___x_1383_, 2, v_v_1529_);
lean_ctor_set(v___x_1383_, 1, v_k_1528_);
lean_ctor_set(v___x_1383_, 0, v___x_1530_);
v___x_1532_ = v___x_1383_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1530_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_k_1528_);
lean_ctor_set(v_reuseFailAlloc_1533_, 2, v_v_1529_);
lean_ctor_set(v_reuseFailAlloc_1533_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1533_, 4, v_r_1233_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
}
}
}
else
{
return v_l_1058_;
}
}
else
{
return v_r_1059_;
}
}
}
else
{
lean_object* v_impl_1540_; lean_object* v___x_1541_; 
v_impl_1540_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1054_, v_l_1058_);
v___x_1541_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1540_))
{
if (!lean_is_scalar(v_r_1059_))
{
lean_object* v_size_1542_; lean_object* v_size_1543_; lean_object* v_k_1544_; lean_object* v_v_1545_; lean_object* v_l_1546_; lean_object* v_r_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; uint8_t v___x_1550_; 
v_size_1542_ = lean_ctor_get(v_impl_1540_, 0);
v_size_1543_ = lean_ctor_get(v_r_1059_, 0);
v_k_1544_ = lean_ctor_get(v_r_1059_, 1);
v_v_1545_ = lean_ctor_get(v_r_1059_, 2);
v_l_1546_ = lean_ctor_get(v_r_1059_, 3);
lean_inc(v_l_1546_);
v_r_1547_ = lean_ctor_get(v_r_1059_, 4);
v___x_1548_ = lean_unsigned_to_nat(3u);
v___x_1549_ = lean_nat_mul(v___x_1548_, v_size_1542_);
v___x_1550_ = lean_nat_dec_lt(v___x_1549_, v_size_1543_);
lean_dec(v___x_1549_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1554_; 
lean_dec(v_l_1546_);
v___x_1551_ = lean_nat_add(v___x_1541_, v_size_1542_);
v___x_1552_ = lean_nat_add(v___x_1551_, v_size_1543_);
lean_dec(v___x_1551_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 3, v_impl_1540_);
lean_ctor_set(v___x_1061_, 0, v___x_1552_);
v___x_1554_ = v___x_1061_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1552_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_impl_1540_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v_r_1059_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
else
{
lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1619_; 
lean_inc(v_r_1547_);
lean_inc(v_v_1545_);
lean_inc(v_k_1544_);
lean_inc(v_size_1543_);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; lean_object* v_unused_1621_; lean_object* v_unused_1622_; lean_object* v_unused_1623_; lean_object* v_unused_1624_; 
v_unused_1620_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1620_);
v_unused_1621_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1621_);
v_unused_1622_ = lean_ctor_get(v_r_1059_, 2);
lean_dec(v_unused_1622_);
v_unused_1623_ = lean_ctor_get(v_r_1059_, 1);
lean_dec(v_unused_1623_);
v_unused_1624_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1624_);
v___x_1557_ = v_r_1059_;
v_isShared_1558_ = v_isSharedCheck_1619_;
goto v_resetjp_1556_;
}
else
{
lean_dec(v_r_1059_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1619_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
lean_object* v_size_1559_; lean_object* v_k_1560_; lean_object* v_v_1561_; lean_object* v_l_1562_; lean_object* v_r_1563_; lean_object* v_size_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; uint8_t v___x_1567_; 
v_size_1559_ = lean_ctor_get(v_l_1546_, 0);
v_k_1560_ = lean_ctor_get(v_l_1546_, 1);
v_v_1561_ = lean_ctor_get(v_l_1546_, 2);
v_l_1562_ = lean_ctor_get(v_l_1546_, 3);
v_r_1563_ = lean_ctor_get(v_l_1546_, 4);
v_size_1564_ = lean_ctor_get(v_r_1547_, 0);
v___x_1565_ = lean_unsigned_to_nat(2u);
v___x_1566_ = lean_nat_mul(v___x_1565_, v_size_1564_);
v___x_1567_ = lean_nat_dec_lt(v_size_1559_, v___x_1566_);
lean_dec(v___x_1566_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1595_; 
lean_inc(v_r_1563_);
lean_inc(v_l_1562_);
lean_inc(v_v_1561_);
lean_inc(v_k_1560_);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_l_1546_);
if (v_isSharedCheck_1595_ == 0)
{
lean_object* v_unused_1596_; lean_object* v_unused_1597_; lean_object* v_unused_1598_; lean_object* v_unused_1599_; lean_object* v_unused_1600_; 
v_unused_1596_ = lean_ctor_get(v_l_1546_, 4);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_l_1546_, 3);
lean_dec(v_unused_1597_);
v_unused_1598_ = lean_ctor_get(v_l_1546_, 2);
lean_dec(v_unused_1598_);
v_unused_1599_ = lean_ctor_get(v_l_1546_, 1);
lean_dec(v_unused_1599_);
v_unused_1600_ = lean_ctor_get(v_l_1546_, 0);
lean_dec(v_unused_1600_);
v___x_1569_ = v_l_1546_;
v_isShared_1570_ = v_isSharedCheck_1595_;
goto v_resetjp_1568_;
}
else
{
lean_dec(v_l_1546_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1595_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1576_; lean_object* v___y_1585_; 
v___x_1571_ = lean_nat_add(v___x_1541_, v_size_1542_);
v___x_1572_ = lean_nat_add(v___x_1571_, v_size_1543_);
lean_dec(v_size_1543_);
if (!lean_is_scalar(v_l_1562_))
{
lean_object* v_size_1593_; 
v_size_1593_ = lean_ctor_get(v_l_1562_, 0);
lean_inc(v_size_1593_);
v___y_1585_ = v_size_1593_;
goto v___jp_1584_;
}
else
{
lean_object* v___x_1594_; 
v___x_1594_ = lean_unsigned_to_nat(0u);
v___y_1585_ = v___x_1594_;
goto v___jp_1584_;
}
v___jp_1573_:
{
lean_object* v___x_1577_; lean_object* v___x_1579_; 
v___x_1577_ = lean_nat_add(v___y_1575_, v___y_1576_);
lean_dec(v___y_1576_);
lean_dec(v___y_1575_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v_r_1547_);
lean_ctor_set(v___x_1569_, 3, v_r_1563_);
lean_ctor_set(v___x_1569_, 2, v_v_1545_);
lean_ctor_set(v___x_1569_, 1, v_k_1544_);
lean_ctor_set(v___x_1569_, 0, v___x_1577_);
v___x_1579_ = v___x_1569_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1577_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_k_1544_);
lean_ctor_set(v_reuseFailAlloc_1583_, 2, v_v_1545_);
lean_ctor_set(v_reuseFailAlloc_1583_, 3, v_r_1563_);
lean_ctor_set(v_reuseFailAlloc_1583_, 4, v_r_1547_);
v___x_1579_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1581_; 
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 4, v___x_1579_);
lean_ctor_set(v___x_1557_, 3, v___y_1574_);
lean_ctor_set(v___x_1557_, 2, v_v_1561_);
lean_ctor_set(v___x_1557_, 1, v_k_1560_);
lean_ctor_set(v___x_1557_, 0, v___x_1572_);
v___x_1581_ = v___x_1557_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_k_1560_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v_v_1561_);
lean_ctor_set(v_reuseFailAlloc_1582_, 3, v___y_1574_);
lean_ctor_set(v_reuseFailAlloc_1582_, 4, v___x_1579_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
v___jp_1584_:
{
lean_object* v___x_1586_; lean_object* v___x_1588_; 
v___x_1586_ = lean_nat_add(v___x_1571_, v___y_1585_);
lean_dec(v___y_1585_);
lean_dec(v___x_1571_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_l_1562_);
lean_ctor_set(v___x_1061_, 3, v_impl_1540_);
lean_ctor_set(v___x_1061_, 0, v___x_1586_);
v___x_1588_ = v___x_1061_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1586_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v_impl_1540_);
lean_ctor_set(v_reuseFailAlloc_1592_, 4, v_l_1562_);
v___x_1588_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
lean_object* v___x_1589_; 
v___x_1589_ = lean_nat_add(v___x_1541_, v_size_1564_);
if (!lean_is_scalar(v_r_1563_))
{
lean_object* v_size_1590_; 
v_size_1590_ = lean_ctor_get(v_r_1563_, 0);
lean_inc(v_size_1590_);
v___y_1574_ = v___x_1588_;
v___y_1575_ = v___x_1589_;
v___y_1576_ = v_size_1590_;
goto v___jp_1573_;
}
else
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_unsigned_to_nat(0u);
v___y_1574_ = v___x_1588_;
v___y_1575_ = v___x_1589_;
v___y_1576_ = v___x_1591_;
goto v___jp_1573_;
}
}
}
}
}
else
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1605_; 
lean_del_object(v___x_1061_);
v___x_1601_ = lean_nat_add(v___x_1541_, v_size_1542_);
v___x_1602_ = lean_nat_add(v___x_1601_, v_size_1543_);
lean_dec(v_size_1543_);
v___x_1603_ = lean_nat_add(v___x_1601_, v_size_1559_);
lean_dec(v___x_1601_);
lean_inc_ref(v_impl_1540_);
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 4, v_l_1546_);
lean_ctor_set(v___x_1557_, 3, v_impl_1540_);
lean_ctor_set(v___x_1557_, 2, v_v_1057_);
lean_ctor_set(v___x_1557_, 1, v_k_1056_);
lean_ctor_set(v___x_1557_, 0, v___x_1603_);
v___x_1605_ = v___x_1557_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1603_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1618_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1618_, 3, v_impl_1540_);
lean_ctor_set(v_reuseFailAlloc_1618_, 4, v_l_1546_);
v___x_1605_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1612_; 
v_isSharedCheck_1612_ = !lean_is_exclusive(v_impl_1540_);
if (v_isSharedCheck_1612_ == 0)
{
lean_object* v_unused_1613_; lean_object* v_unused_1614_; lean_object* v_unused_1615_; lean_object* v_unused_1616_; lean_object* v_unused_1617_; 
v_unused_1613_ = lean_ctor_get(v_impl_1540_, 4);
lean_dec(v_unused_1613_);
v_unused_1614_ = lean_ctor_get(v_impl_1540_, 3);
lean_dec(v_unused_1614_);
v_unused_1615_ = lean_ctor_get(v_impl_1540_, 2);
lean_dec(v_unused_1615_);
v_unused_1616_ = lean_ctor_get(v_impl_1540_, 1);
lean_dec(v_unused_1616_);
v_unused_1617_ = lean_ctor_get(v_impl_1540_, 0);
lean_dec(v_unused_1617_);
v___x_1607_ = v_impl_1540_;
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
else
{
lean_dec(v_impl_1540_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1612_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1610_; 
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 4, v_r_1547_);
lean_ctor_set(v___x_1607_, 3, v___x_1605_);
lean_ctor_set(v___x_1607_, 2, v_v_1545_);
lean_ctor_set(v___x_1607_, 1, v_k_1544_);
lean_ctor_set(v___x_1607_, 0, v___x_1602_);
v___x_1610_ = v___x_1607_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1602_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_k_1544_);
lean_ctor_set(v_reuseFailAlloc_1611_, 2, v_v_1545_);
lean_ctor_set(v_reuseFailAlloc_1611_, 3, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1611_, 4, v_r_1547_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1625_; lean_object* v___x_1626_; lean_object* v___x_1628_; 
v_size_1625_ = lean_ctor_get(v_impl_1540_, 0);
v___x_1626_ = lean_nat_add(v___x_1541_, v_size_1625_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 3, v_impl_1540_);
lean_ctor_set(v___x_1061_, 0, v___x_1626_);
v___x_1628_ = v___x_1061_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1626_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1629_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1629_, 3, v_impl_1540_);
lean_ctor_set(v_reuseFailAlloc_1629_, 4, v_r_1059_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1059_))
{
lean_object* v_l_1630_; 
v_l_1630_ = lean_ctor_get(v_r_1059_, 3);
lean_inc(v_l_1630_);
if (!lean_is_scalar(v_l_1630_))
{
lean_object* v_r_1631_; 
v_r_1631_ = lean_ctor_get(v_r_1059_, 4);
lean_inc(v_r_1631_);
if (!lean_is_scalar(v_r_1631_))
{
lean_object* v_size_1632_; lean_object* v_k_1633_; lean_object* v_v_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1647_; 
v_size_1632_ = lean_ctor_get(v_r_1059_, 0);
v_k_1633_ = lean_ctor_get(v_r_1059_, 1);
v_v_1634_ = lean_ctor_get(v_r_1059_, 2);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1647_ == 0)
{
lean_object* v_unused_1648_; lean_object* v_unused_1649_; 
v_unused_1648_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1648_);
v_unused_1649_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1649_);
v___x_1636_ = v_r_1059_;
v_isShared_1637_ = v_isSharedCheck_1647_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_v_1634_);
lean_inc(v_k_1633_);
lean_inc(v_size_1632_);
lean_dec(v_r_1059_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1647_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v_size_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1642_; 
v_size_1638_ = lean_ctor_get(v_l_1630_, 0);
v___x_1639_ = lean_nat_add(v___x_1541_, v_size_1632_);
lean_dec(v_size_1632_);
v___x_1640_ = lean_nat_add(v___x_1541_, v_size_1638_);
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 4, v_l_1630_);
lean_ctor_set(v___x_1636_, 3, v_impl_1540_);
lean_ctor_set(v___x_1636_, 2, v_v_1057_);
lean_ctor_set(v___x_1636_, 1, v_k_1056_);
lean_ctor_set(v___x_1636_, 0, v___x_1640_);
v___x_1642_ = v___x_1636_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v___x_1640_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1646_, 3, v_impl_1540_);
lean_ctor_set(v_reuseFailAlloc_1646_, 4, v_l_1630_);
v___x_1642_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1644_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_r_1631_);
lean_ctor_set(v___x_1061_, 3, v___x_1642_);
lean_ctor_set(v___x_1061_, 2, v_v_1634_);
lean_ctor_set(v___x_1061_, 1, v_k_1633_);
lean_ctor_set(v___x_1061_, 0, v___x_1639_);
v___x_1644_ = v___x_1061_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v___x_1639_);
lean_ctor_set(v_reuseFailAlloc_1645_, 1, v_k_1633_);
lean_ctor_set(v_reuseFailAlloc_1645_, 2, v_v_1634_);
lean_ctor_set(v_reuseFailAlloc_1645_, 3, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1645_, 4, v_r_1631_);
v___x_1644_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return v___x_1644_;
}
}
}
}
else
{
lean_object* v_k_1650_; lean_object* v_v_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1674_; 
v_k_1650_ = lean_ctor_get(v_r_1059_, 1);
v_v_1651_ = lean_ctor_get(v_r_1059_, 2);
v_isSharedCheck_1674_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1674_ == 0)
{
lean_object* v_unused_1675_; lean_object* v_unused_1676_; lean_object* v_unused_1677_; 
v_unused_1675_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1676_);
v_unused_1677_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1677_);
v___x_1653_ = v_r_1059_;
v_isShared_1654_ = v_isSharedCheck_1674_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_v_1651_);
lean_inc(v_k_1650_);
lean_dec(v_r_1059_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1674_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v_k_1655_; lean_object* v_v_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1670_; 
v_k_1655_ = lean_ctor_get(v_l_1630_, 1);
v_v_1656_ = lean_ctor_get(v_l_1630_, 2);
v_isSharedCheck_1670_ = !lean_is_exclusive(v_l_1630_);
if (v_isSharedCheck_1670_ == 0)
{
lean_object* v_unused_1671_; lean_object* v_unused_1672_; lean_object* v_unused_1673_; 
v_unused_1671_ = lean_ctor_get(v_l_1630_, 4);
lean_dec(v_unused_1671_);
v_unused_1672_ = lean_ctor_get(v_l_1630_, 3);
lean_dec(v_unused_1672_);
v_unused_1673_ = lean_ctor_get(v_l_1630_, 0);
lean_dec(v_unused_1673_);
v___x_1658_ = v_l_1630_;
v_isShared_1659_ = v_isSharedCheck_1670_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_v_1656_);
lean_inc(v_k_1655_);
lean_dec(v_l_1630_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1670_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1660_; lean_object* v___x_1662_; 
v___x_1660_ = lean_unsigned_to_nat(3u);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 4, v_r_1631_);
lean_ctor_set(v___x_1658_, 3, v_r_1631_);
lean_ctor_set(v___x_1658_, 2, v_v_1057_);
lean_ctor_set(v___x_1658_, 1, v_k_1056_);
lean_ctor_set(v___x_1658_, 0, v___x_1541_);
v___x_1662_ = v___x_1658_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1669_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1669_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1669_, 3, v_r_1631_);
lean_ctor_set(v_reuseFailAlloc_1669_, 4, v_r_1631_);
v___x_1662_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
lean_object* v___x_1664_; 
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 3, v_r_1631_);
lean_ctor_set(v___x_1653_, 0, v___x_1541_);
v___x_1664_ = v___x_1653_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1668_, 1, v_k_1650_);
lean_ctor_set(v_reuseFailAlloc_1668_, 2, v_v_1651_);
lean_ctor_set(v_reuseFailAlloc_1668_, 3, v_r_1631_);
lean_ctor_set(v_reuseFailAlloc_1668_, 4, v_r_1631_);
v___x_1664_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
lean_object* v___x_1666_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v___x_1664_);
lean_ctor_set(v___x_1061_, 3, v___x_1662_);
lean_ctor_set(v___x_1061_, 2, v_v_1656_);
lean_ctor_set(v___x_1061_, 1, v_k_1655_);
lean_ctor_set(v___x_1061_, 0, v___x_1660_);
v___x_1666_ = v___x_1061_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v___x_1660_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v_k_1655_);
lean_ctor_set(v_reuseFailAlloc_1667_, 2, v_v_1656_);
lean_ctor_set(v_reuseFailAlloc_1667_, 3, v___x_1662_);
lean_ctor_set(v_reuseFailAlloc_1667_, 4, v___x_1664_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
return v___x_1666_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1678_; 
v_r_1678_ = lean_ctor_get(v_r_1059_, 4);
lean_inc(v_r_1678_);
if (!lean_is_scalar(v_r_1678_))
{
lean_object* v_k_1679_; lean_object* v_v_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1691_; 
v_k_1679_ = lean_ctor_get(v_r_1059_, 1);
v_v_1680_ = lean_ctor_get(v_r_1059_, 2);
v_isSharedCheck_1691_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1691_ == 0)
{
lean_object* v_unused_1692_; lean_object* v_unused_1693_; lean_object* v_unused_1694_; 
v_unused_1692_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1692_);
v_unused_1693_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1693_);
v_unused_1694_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1694_);
v___x_1682_ = v_r_1059_;
v_isShared_1683_ = v_isSharedCheck_1691_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_v_1680_);
lean_inc(v_k_1679_);
lean_dec(v_r_1059_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1691_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___x_1684_; lean_object* v___x_1686_; 
v___x_1684_ = lean_unsigned_to_nat(3u);
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 4, v_l_1630_);
lean_ctor_set(v___x_1682_, 2, v_v_1057_);
lean_ctor_set(v___x_1682_, 1, v_k_1056_);
lean_ctor_set(v___x_1682_, 0, v___x_1541_);
v___x_1686_ = v___x_1682_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1690_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1690_, 3, v_l_1630_);
lean_ctor_set(v_reuseFailAlloc_1690_, 4, v_l_1630_);
v___x_1686_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
lean_object* v___x_1688_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v_r_1678_);
lean_ctor_set(v___x_1061_, 3, v___x_1686_);
lean_ctor_set(v___x_1061_, 2, v_v_1680_);
lean_ctor_set(v___x_1061_, 1, v_k_1679_);
lean_ctor_set(v___x_1061_, 0, v___x_1684_);
v___x_1688_ = v___x_1061_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___x_1684_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v_k_1679_);
lean_ctor_set(v_reuseFailAlloc_1689_, 2, v_v_1680_);
lean_ctor_set(v_reuseFailAlloc_1689_, 3, v___x_1686_);
lean_ctor_set(v_reuseFailAlloc_1689_, 4, v_r_1678_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
return v___x_1688_;
}
}
}
}
else
{
lean_object* v_size_1695_; lean_object* v_k_1696_; lean_object* v_v_1697_; lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1708_; 
v_size_1695_ = lean_ctor_get(v_r_1059_, 0);
v_k_1696_ = lean_ctor_get(v_r_1059_, 1);
v_v_1697_ = lean_ctor_get(v_r_1059_, 2);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; lean_object* v_unused_1710_; 
v_unused_1709_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1709_);
v_unused_1710_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1710_);
v___x_1699_ = v_r_1059_;
v_isShared_1700_ = v_isSharedCheck_1708_;
goto v_resetjp_1698_;
}
else
{
lean_inc(v_v_1697_);
lean_inc(v_k_1696_);
lean_inc(v_size_1695_);
lean_dec(v_r_1059_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1708_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v___x_1702_; 
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 3, v_r_1678_);
v___x_1702_ = v___x_1699_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_size_1695_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v_k_1696_);
lean_ctor_set(v_reuseFailAlloc_1707_, 2, v_v_1697_);
lean_ctor_set(v_reuseFailAlloc_1707_, 3, v_r_1678_);
lean_ctor_set(v_reuseFailAlloc_1707_, 4, v_r_1678_);
v___x_1702_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
lean_object* v___x_1703_; lean_object* v___x_1705_; 
v___x_1703_ = lean_unsigned_to_nat(2u);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 4, v___x_1702_);
lean_ctor_set(v___x_1061_, 3, v_r_1678_);
lean_ctor_set(v___x_1061_, 0, v___x_1703_);
v___x_1705_ = v___x_1061_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v___x_1703_);
lean_ctor_set(v_reuseFailAlloc_1706_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1706_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1706_, 3, v_r_1678_);
lean_ctor_set(v_reuseFailAlloc_1706_, 4, v___x_1702_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
}
}
}
else
{
lean_object* v___x_1712_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 3, v_r_1059_);
lean_ctor_set(v___x_1061_, 0, v___x_1541_);
v___x_1712_ = v___x_1061_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1713_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1713_, 3, v_r_1059_);
lean_ctor_set(v_reuseFailAlloc_1713_, 4, v_r_1059_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
}
}
}
}
else
{
return v_t_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg___boxed(lean_object* v_k_1716_, lean_object* v_t_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1716_, v_t_1717_);
lean_dec(v_k_1716_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(lean_object* v_init_1719_, lean_object* v_x_1720_){
_start:
{
if (!lean_is_scalar(v_x_1720_))
{
lean_object* v_v_1721_; lean_object* v_l_1722_; lean_object* v_r_1723_; lean_object* v___x_1724_; lean_object* v_ordered_1725_; lean_object* v_index_1726_; lean_object* v_lin_1727_; lean_object* v_k_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v_i_1732_; lean_object* v___x_1733_; 
v_v_1721_ = lean_ctor_get(v_x_1720_, 2);
lean_inc(v_v_1721_);
v_l_1722_ = lean_ctor_get(v_x_1720_, 3);
lean_inc(v_l_1722_);
v_r_1723_ = lean_ctor_get(v_x_1720_, 4);
lean_inc(v_r_1723_);
lean_dec_ref_known(v_x_1720_, 5);
v___x_1724_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_init_1719_, v_r_1723_);
v_ordered_1725_ = lean_ctor_get(v___x_1724_, 0);
v_index_1726_ = lean_ctor_get(v___x_1724_, 1);
v_lin_1727_ = lean_ctor_get(v_v_1721_, 0);
v_k_1728_ = lean_ctor_get(v_v_1721_, 1);
v___x_1729_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1730_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_ordered_1725_, v___x_1729_);
v___x_1731_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v_i_1732_ = lean_int_sub(v___x_1730_, v___x_1731_);
lean_dec(v___x_1730_);
lean_inc_ref(v___x_1724_);
v___x_1733_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v___x_1724_, v_lin_1727_);
if (lean_obj_tag(v___x_1733_) == 1)
{
lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1750_; 
lean_inc_ref(v_index_1726_);
lean_inc(v_ordered_1725_);
v_isSharedCheck_1750_ = !lean_is_exclusive(v___x_1724_);
if (v_isSharedCheck_1750_ == 0)
{
lean_object* v_unused_1751_; lean_object* v_unused_1752_; 
v_unused_1751_ = lean_ctor_get(v___x_1724_, 1);
lean_dec(v_unused_1751_);
v_unused_1752_ = lean_ctor_get(v___x_1724_, 0);
lean_dec(v_unused_1752_);
v___x_1735_ = v___x_1724_;
v_isShared_1736_ = v_isSharedCheck_1750_;
goto v_resetjp_1734_;
}
else
{
lean_dec(v___x_1724_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1750_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v_val_1737_; lean_object* v_snd_1738_; lean_object* v_fst_1739_; lean_object* v_k_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
v_val_1737_ = lean_ctor_get(v___x_1733_, 0);
lean_inc(v_val_1737_);
lean_dec_ref_known(v___x_1733_, 1);
v_snd_1738_ = lean_ctor_get(v_val_1737_, 1);
lean_inc(v_snd_1738_);
v_fst_1739_ = lean_ctor_get(v_val_1737_, 0);
lean_inc(v_fst_1739_);
lean_dec(v_val_1737_);
v_k_1740_ = lean_ctor_get(v_snd_1738_, 1);
v___x_1741_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_fst_1739_, v_ordered_1725_);
lean_dec(v_fst_1739_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 0, v___x_1741_);
v___x_1743_ = v___x_1735_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___x_1741_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_index_1726_);
v___x_1743_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
uint8_t v___x_1744_; 
v___x_1744_ = lean_int_dec_lt(v_k_1728_, v_k_1740_);
if (v___x_1744_ == 0)
{
lean_object* v___x_1745_; 
lean_dec(v_snd_1738_);
v___x_1745_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1743_, v_i_1732_, v_v_1721_);
v_init_1719_ = v___x_1745_;
v_x_1720_ = v_l_1722_;
goto _start;
}
else
{
lean_object* v___x_1747_; 
lean_dec(v_v_1721_);
v___x_1747_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1743_, v_i_1732_, v_snd_1738_);
v_init_1719_ = v___x_1747_;
v_x_1720_ = v_l_1722_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1753_; 
lean_dec(v___x_1733_);
v___x_1753_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1724_, v_i_1732_, v_v_1721_);
v_init_1719_ = v___x_1753_;
v_x_1720_ = v_l_1722_;
goto _start;
}
}
else
{
return v_init_1719_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds(lean_object* v_as_1755_, lean_object* v_bs_1756_){
_start:
{
lean_object* v_ordered_1757_; 
v_ordered_1757_ = lean_ctor_get(v_as_1755_, 0);
if (!lean_is_scalar(v_ordered_1757_))
{
lean_object* v_ordered_1758_; 
v_ordered_1758_ = lean_ctor_get(v_bs_1756_, 0);
if (!lean_is_scalar(v_ordered_1758_))
{
lean_object* v_size_1759_; lean_object* v_size_1760_; uint8_t v___x_1761_; 
v_size_1759_ = lean_ctor_get(v_ordered_1757_, 0);
v_size_1760_ = lean_ctor_get(v_ordered_1758_, 0);
v___x_1761_ = lean_nat_dec_le(v_size_1760_, v_size_1759_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; 
lean_inc_ref(v_ordered_1757_);
lean_dec_ref(v_as_1755_);
v___x_1762_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_bs_1756_, v_ordered_1757_);
return v___x_1762_;
}
else
{
lean_object* v___x_1763_; 
lean_inc_ref(v_ordered_1758_);
lean_dec_ref(v_bs_1756_);
v___x_1763_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_as_1755_, v_ordered_1758_);
return v___x_1763_;
}
}
else
{
lean_dec_ref(v_bs_1756_);
return v_as_1755_;
}
}
else
{
lean_dec_ref(v_as_1755_);
return v_bs_1756_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(lean_object* v_00_u03b2_1764_, lean_object* v_k_1765_, lean_object* v_t_1766_, lean_object* v_h_1767_){
_start:
{
lean_object* v___x_1768_; 
v___x_1768_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1765_, v_t_1766_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___boxed(lean_object* v_00_u03b2_1769_, lean_object* v_k_1770_, lean_object* v_t_1771_, lean_object* v_h_1772_){
_start:
{
lean_object* v_res_1773_; 
v_res_1773_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(v_00_u03b2_1769_, v_k_1770_, v_t_1771_, v_h_1772_);
lean_dec(v_k_1770_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3(lean_object* v_init_1774_, lean_object* v_t_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1774_, v_t_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(lean_object* v_snd_1777_, lean_object* v_bs_1778_, lean_object* v_as_1779_, lean_object* v_init_1780_, lean_object* v_x_1781_){
_start:
{
if (!lean_is_scalar(v_x_1781_))
{
lean_object* v_k_1782_; lean_object* v_v_1783_; lean_object* v_l_1784_; lean_object* v_r_1785_; lean_object* v___x_1786_; lean_object* v_a_1787_; lean_object* v___y_1789_; lean_object* v___y_1790_; lean_object* v_lin_1793_; lean_object* v_k_1794_; lean_object* v___x_1795_; 
v_k_1782_ = lean_ctor_get(v_x_1781_, 1);
lean_inc(v_k_1782_);
v_v_1783_ = lean_ctor_get(v_x_1781_, 2);
lean_inc(v_v_1783_);
v_l_1784_ = lean_ctor_get(v_x_1781_, 3);
lean_inc(v_l_1784_);
v_r_1785_ = lean_ctor_get(v_x_1781_, 4);
lean_inc(v_r_1785_);
lean_dec_ref_known(v_x_1781_, 5);
lean_inc_ref_n(v_snd_1777_, 2);
v___x_1786_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1777_, v_bs_1778_, v_as_1779_, v_init_1780_, v_l_1784_);
v_a_1787_ = lean_ctor_get(v___x_1786_, 0);
lean_inc(v_a_1787_);
lean_dec_ref(v___x_1786_);
v_lin_1793_ = lean_ctor_get(v_v_1783_, 0);
v_k_1794_ = lean_ctor_get(v_v_1783_, 1);
v___x_1795_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_snd_1777_, v_lin_1793_);
if (lean_obj_tag(v___x_1795_) == 1)
{
lean_object* v_val_1796_; lean_object* v_fst_1797_; lean_object* v_snd_1798_; lean_object* v___y_1800_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1808_; lean_object* v_ordered_1812_; 
v_val_1796_ = lean_ctor_get(v___x_1795_, 0);
lean_inc(v_val_1796_);
lean_dec_ref_known(v___x_1795_, 1);
v_fst_1797_ = lean_ctor_get(v_val_1796_, 0);
lean_inc(v_fst_1797_);
v_snd_1798_ = lean_ctor_get(v_val_1796_, 1);
lean_inc(v_snd_1798_);
lean_dec(v_val_1796_);
v_ordered_1812_ = lean_ctor_get(v_as_1779_, 0);
if (!lean_is_scalar(v_ordered_1812_))
{
lean_object* v_size_1813_; 
v_size_1813_ = lean_ctor_get(v_ordered_1812_, 0);
v___y_1808_ = v_size_1813_;
goto v___jp_1807_;
}
else
{
lean_object* v___x_1814_; 
v___x_1814_ = lean_unsigned_to_nat(0u);
v___y_1808_ = v___x_1814_;
goto v___jp_1807_;
}
v___jp_1799_:
{
lean_object* v_k_1801_; uint8_t v___x_1802_; 
v_k_1801_ = lean_ctor_get(v_snd_1798_, 1);
v___x_1802_ = lean_int_dec_le(v_k_1794_, v_k_1801_);
if (v___x_1802_ == 0)
{
lean_dec(v_v_1783_);
v___y_1789_ = v___y_1800_;
v___y_1790_ = v_snd_1798_;
goto v___jp_1788_;
}
else
{
lean_dec(v_snd_1798_);
v___y_1789_ = v___y_1800_;
v___y_1790_ = v_v_1783_;
goto v___jp_1788_;
}
}
v___jp_1803_:
{
uint8_t v___x_1806_; 
v___x_1806_ = lean_nat_dec_le(v___y_1804_, v___y_1805_);
if (v___x_1806_ == 0)
{
lean_dec(v_k_1782_);
v___y_1800_ = v_fst_1797_;
goto v___jp_1799_;
}
else
{
lean_dec(v_fst_1797_);
v___y_1800_ = v_k_1782_;
goto v___jp_1799_;
}
}
v___jp_1807_:
{
lean_object* v_ordered_1809_; 
v_ordered_1809_ = lean_ctor_get(v_bs_1778_, 0);
if (!lean_is_scalar(v_ordered_1809_))
{
lean_object* v_size_1810_; 
v_size_1810_ = lean_ctor_get(v_ordered_1809_, 0);
v___y_1804_ = v___y_1808_;
v___y_1805_ = v_size_1810_;
goto v___jp_1803_;
}
else
{
lean_object* v___x_1811_; 
v___x_1811_ = lean_unsigned_to_nat(0u);
v___y_1804_ = v___y_1808_;
v___y_1805_ = v___x_1811_;
goto v___jp_1803_;
}
}
}
else
{
lean_dec(v___x_1795_);
lean_dec(v_v_1783_);
lean_dec(v_k_1782_);
v_init_1780_ = v_a_1787_;
v_x_1781_ = v_r_1785_;
goto _start;
}
v___jp_1788_:
{
lean_object* v___x_1791_; 
v___x_1791_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_a_1787_, v___y_1789_, v___y_1790_);
v_init_1780_ = v___x_1791_;
v_x_1781_ = v_r_1785_;
goto _start;
}
}
else
{
lean_object* v___x_1816_; 
lean_dec_ref(v_snd_1777_);
v___x_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1816_, 0, v_init_1780_);
return v___x_1816_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0___boxed(lean_object* v_snd_1817_, lean_object* v_bs_1818_, lean_object* v_as_1819_, lean_object* v_init_1820_, lean_object* v_x_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1817_, v_bs_1818_, v_as_1819_, v_init_1820_, v_x_1821_);
lean_dec_ref(v_as_1819_);
lean_dec_ref(v_bs_1818_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds(lean_object* v_as_1823_, lean_object* v_bs_1824_){
_start:
{
lean_object* v_ordered_1826_; lean_object* v_snd_1827_; lean_object* v_ordered_1831_; lean_object* v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1838_; 
v_ordered_1831_ = lean_ctor_get(v_as_1823_, 0);
if (!lean_is_scalar(v_ordered_1831_))
{
lean_object* v_size_1842_; 
v_size_1842_ = lean_ctor_get(v_ordered_1831_, 0);
lean_inc(v_size_1842_);
v___y_1838_ = v_size_1842_;
goto v___jp_1837_;
}
else
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_unsigned_to_nat(0u);
v___y_1838_ = v___x_1843_;
goto v___jp_1837_;
}
v___jp_1825_:
{
lean_object* v_result_1828_; lean_object* v___x_1829_; lean_object* v_a_1830_; 
v_result_1828_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_1829_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1827_, v_bs_1824_, v_as_1823_, v_result_1828_, v_ordered_1826_);
lean_dec_ref(v_as_1823_);
lean_dec_ref(v_bs_1824_);
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_a_1830_);
lean_dec_ref(v___x_1829_);
return v_a_1830_;
}
v___jp_1832_:
{
uint8_t v___x_1835_; 
v___x_1835_ = lean_nat_dec_le(v___y_1833_, v___y_1834_);
lean_dec(v___y_1834_);
lean_dec(v___y_1833_);
if (v___x_1835_ == 0)
{
lean_object* v_ordered_1836_; 
v_ordered_1836_ = lean_ctor_get(v_bs_1824_, 0);
lean_inc_ref(v_as_1823_);
lean_inc(v_ordered_1836_);
v_ordered_1826_ = v_ordered_1836_;
v_snd_1827_ = v_as_1823_;
goto v___jp_1825_;
}
else
{
lean_inc_ref(v_bs_1824_);
lean_inc(v_ordered_1831_);
v_ordered_1826_ = v_ordered_1831_;
v_snd_1827_ = v_bs_1824_;
goto v___jp_1825_;
}
}
v___jp_1837_:
{
lean_object* v_ordered_1839_; 
v_ordered_1839_ = lean_ctor_get(v_bs_1824_, 0);
if (!lean_is_scalar(v_ordered_1839_))
{
lean_object* v_size_1840_; 
v_size_1840_ = lean_ctor_get(v_ordered_1839_, 0);
lean_inc(v_size_1840_);
v___y_1833_ = v___y_1838_;
v___y_1834_ = v_size_1840_;
goto v___jp_1832_;
}
else
{
lean_object* v___x_1841_; 
v___x_1841_ = lean_unsigned_to_nat(0u);
v___y_1833_ = v___y_1838_;
v___y_1834_ = v___x_1841_;
goto v___jp_1832_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(lean_object* v_a_1844_, lean_object* v_x_1845_){
_start:
{
if (!lean_is_scalar(v_x_1845_))
{
lean_object* v_key_1847_; lean_object* v_value_1848_; lean_object* v_tail_1849_; size_t v___x_1850_; size_t v___x_1851_; uint8_t v___x_1852_; 
v_key_1847_ = lean_ctor_get(v_x_1845_, 0);
v_value_1848_ = lean_ctor_get(v_x_1845_, 1);
v_tail_1849_ = lean_ctor_get(v_x_1845_, 2);
v___x_1850_ = lean_ptr_addr(v_key_1847_);
v___x_1851_ = lean_ptr_addr(v_a_1844_);
v___x_1852_ = lean_usize_dec_eq(v___x_1850_, v___x_1851_);
if (v___x_1852_ == 0)
{
v_x_1845_ = v_tail_1849_;
goto _start;
}
else
{
lean_object* v___x_1854_; 
lean_inc(v_value_1848_);
v___x_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1854_, 0, v_value_1848_);
return v___x_1854_;
}
}
else
{
lean_object* v___x_1846_; 
v___x_1846_ = lean_box(0);
return v___x_1846_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg___boxed(lean_object* v_a_1855_, lean_object* v_x_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1855_, v_x_1856_);
lean_dec(v_x_1856_);
lean_dec_ref(v_a_1855_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(lean_object* v_x_1858_, lean_object* v_x_1859_){
_start:
{
if (!lean_is_scalar(v_x_1859_))
{
lean_object* v_key_1860_; lean_object* v_value_1861_; lean_object* v_tail_1862_; lean_object* v___x_1864_; uint8_t v_isShared_1865_; uint8_t v_isSharedCheck_1888_; 
v_key_1860_ = lean_ctor_get(v_x_1859_, 0);
v_value_1861_ = lean_ctor_get(v_x_1859_, 1);
v_tail_1862_ = lean_ctor_get(v_x_1859_, 2);
v_isSharedCheck_1888_ = !lean_is_exclusive(v_x_1859_);
if (v_isSharedCheck_1888_ == 0)
{
v___x_1864_ = v_x_1859_;
v_isShared_1865_ = v_isSharedCheck_1888_;
goto v_resetjp_1863_;
}
else
{
lean_inc(v_tail_1862_);
lean_inc(v_value_1861_);
lean_inc(v_key_1860_);
lean_dec(v_x_1859_);
v___x_1864_ = lean_box(0);
v_isShared_1865_ = v_isSharedCheck_1888_;
goto v_resetjp_1863_;
}
v_resetjp_1863_:
{
lean_object* v___x_1866_; size_t v___x_1867_; size_t v___x_1868_; size_t v___x_1869_; uint64_t v___x_1870_; uint64_t v___x_1871_; uint64_t v___x_1872_; uint64_t v_fold_1873_; uint64_t v___x_1874_; uint64_t v___x_1875_; uint64_t v___x_1876_; size_t v___x_1877_; size_t v___x_1878_; size_t v___x_1879_; size_t v___x_1880_; size_t v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1884_; 
v___x_1866_ = lean_array_get_size(v_x_1858_);
v___x_1867_ = lean_ptr_addr(v_key_1860_);
v___x_1868_ = ((size_t)3ULL);
v___x_1869_ = lean_usize_shift_right(v___x_1867_, v___x_1868_);
v___x_1870_ = lean_usize_to_uint64(v___x_1869_);
v___x_1871_ = 32ULL;
v___x_1872_ = lean_uint64_shift_right(v___x_1870_, v___x_1871_);
v_fold_1873_ = lean_uint64_xor(v___x_1870_, v___x_1872_);
v___x_1874_ = 16ULL;
v___x_1875_ = lean_uint64_shift_right(v_fold_1873_, v___x_1874_);
v___x_1876_ = lean_uint64_xor(v_fold_1873_, v___x_1875_);
v___x_1877_ = lean_uint64_to_usize(v___x_1876_);
v___x_1878_ = lean_usize_of_nat(v___x_1866_);
v___x_1879_ = ((size_t)1ULL);
v___x_1880_ = lean_usize_sub(v___x_1878_, v___x_1879_);
v___x_1881_ = lean_usize_land(v___x_1877_, v___x_1880_);
v___x_1882_ = lean_array_uget_borrowed(v_x_1858_, v___x_1881_);
lean_inc(v___x_1882_);
if (v_isShared_1865_ == 0)
{
lean_ctor_set(v___x_1864_, 2, v___x_1882_);
v___x_1884_ = v___x_1864_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v_key_1860_);
lean_ctor_set(v_reuseFailAlloc_1887_, 1, v_value_1861_);
lean_ctor_set(v_reuseFailAlloc_1887_, 2, v___x_1882_);
v___x_1884_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
lean_object* v___x_1885_; 
v___x_1885_ = lean_array_uset(v_x_1858_, v___x_1881_, v___x_1884_);
v_x_1858_ = v___x_1885_;
v_x_1859_ = v_tail_1862_;
goto _start;
}
}
}
else
{
return v_x_1858_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(lean_object* v_i_1889_, lean_object* v_source_1890_, lean_object* v_target_1891_){
_start:
{
lean_object* v___x_1892_; uint8_t v___x_1893_; 
v___x_1892_ = lean_array_get_size(v_source_1890_);
v___x_1893_ = lean_nat_dec_lt(v_i_1889_, v___x_1892_);
if (v___x_1893_ == 0)
{
lean_dec_ref(v_source_1890_);
lean_dec(v_i_1889_);
return v_target_1891_;
}
else
{
lean_object* v_xs_1894_; lean_object* v_es_1895_; lean_object* v___x_1896_; lean_object* v_source_1897_; lean_object* v_target_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; 
v_xs_1894_ = lean_ensure_exclusive_array(v_source_1890_);
v_es_1895_ = lean_array_fget_borrowed(v_xs_1894_, v_i_1889_);
v___x_1896_ = lean_box(0);
v_source_1897_ = lean_array_fset_exclusive_no_dec(v_xs_1894_, v_i_1889_, v___x_1896_);
v_target_1898_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_target_1891_, v_es_1895_);
v___x_1899_ = lean_unsigned_to_nat(1u);
v___x_1900_ = lean_nat_add(v_i_1889_, v___x_1899_);
lean_dec(v_i_1889_);
v_i_1889_ = v___x_1900_;
v_source_1890_ = v_source_1897_;
v_target_1891_ = v_target_1898_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(lean_object* v_data_1902_){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v_nbuckets_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1903_ = lean_array_get_size(v_data_1902_);
v___x_1904_ = lean_unsigned_to_nat(2u);
v_nbuckets_1905_ = lean_nat_mul(v___x_1903_, v___x_1904_);
v___x_1906_ = lean_unsigned_to_nat(0u);
v___x_1907_ = lean_box(0);
v___x_1908_ = lean_mk_array(v_nbuckets_1905_, v___x_1907_);
v___x_1909_ = lean_array_propagate_mark(v_data_1902_, v___x_1908_);
v___x_1910_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(v___x_1906_, v_data_1902_, v___x_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(lean_object* v_e_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___x_1920_; 
v___x_1920_ = l_Lean_Meta_Sym_shareCommon(v_e_1911_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
if (lean_ptr_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1986_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1986_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1986_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v_vars_1926_; lean_object* v_directions_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1985_; 
v___x_1925_ = lean_st_ref_take(v_a_1912_);
v_vars_1926_ = lean_ctor_get(v___x_1925_, 0);
v_directions_1927_ = lean_ctor_get(v___x_1925_, 1);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1925_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1929_ = v___x_1925_;
v_isShared_1930_ = v_isSharedCheck_1985_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_directions_1927_);
lean_inc(v_vars_1926_);
lean_dec(v___x_1925_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1985_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___y_1932_; lean_object* v___y_1933_; lean_object* v_size_1941_; lean_object* v_buckets_1942_; lean_object* v___x_1943_; size_t v___x_1944_; size_t v___x_1945_; size_t v___x_1946_; uint64_t v___x_1947_; uint64_t v___x_1948_; uint64_t v___x_1949_; uint64_t v_fold_1950_; uint64_t v___x_1951_; uint64_t v___x_1952_; uint64_t v___x_1953_; size_t v___x_1954_; size_t v___x_1955_; size_t v___x_1956_; size_t v___x_1957_; size_t v___x_1958_; lean_object* v_bkt_1959_; lean_object* v___x_1960_; 
v_size_1941_ = lean_ctor_get(v_vars_1926_, 0);
v_buckets_1942_ = lean_ctor_get(v_vars_1926_, 1);
v___x_1943_ = lean_array_get_size(v_buckets_1942_);
v___x_1944_ = lean_ptr_addr(v_a_1921_);
v___x_1945_ = ((size_t)3ULL);
v___x_1946_ = lean_usize_shift_right(v___x_1944_, v___x_1945_);
v___x_1947_ = lean_usize_to_uint64(v___x_1946_);
v___x_1948_ = 32ULL;
v___x_1949_ = lean_uint64_shift_right(v___x_1947_, v___x_1948_);
v_fold_1950_ = lean_uint64_xor(v___x_1947_, v___x_1949_);
v___x_1951_ = 16ULL;
v___x_1952_ = lean_uint64_shift_right(v_fold_1950_, v___x_1951_);
v___x_1953_ = lean_uint64_xor(v_fold_1950_, v___x_1952_);
v___x_1954_ = lean_uint64_to_usize(v___x_1953_);
v___x_1955_ = lean_usize_of_nat(v___x_1943_);
v___x_1956_ = ((size_t)1ULL);
v___x_1957_ = lean_usize_sub(v___x_1955_, v___x_1956_);
v___x_1958_ = lean_usize_land(v___x_1954_, v___x_1957_);
v_bkt_1959_ = lean_array_uget_borrowed(v_buckets_1942_, v___x_1958_);
v___x_1960_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1921_, v_bkt_1959_);
if (!lean_is_scalar(v___x_1960_))
{
lean_object* v_val_1984_; 
lean_dec(v_a_1921_);
v_val_1984_ = lean_ctor_get(v___x_1960_, 0);
lean_inc(v_val_1984_);
lean_dec_ref_known(v___x_1960_, 1);
v___y_1932_ = v_vars_1926_;
v___y_1933_ = v_val_1984_;
goto v___jp_1931_;
}
else
{
lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1981_; 
lean_inc_ref(v_buckets_1942_);
lean_inc(v_size_1941_);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_vars_1926_);
if (v_isSharedCheck_1981_ == 0)
{
lean_object* v_unused_1982_; lean_object* v_unused_1983_; 
v_unused_1982_ = lean_ctor_get(v_vars_1926_, 1);
lean_dec(v_unused_1982_);
v_unused_1983_ = lean_ctor_get(v_vars_1926_, 0);
lean_dec(v_unused_1983_);
v___x_1962_ = v_vars_1926_;
v_isShared_1963_ = v_isSharedCheck_1981_;
goto v_resetjp_1961_;
}
else
{
lean_dec(v_vars_1926_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1981_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1964_; lean_object* v_size_x27_1965_; lean_object* v___x_1966_; lean_object* v_buckets_x27_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; uint8_t v___x_1973_; 
v___x_1964_ = lean_unsigned_to_nat(1u);
v_size_x27_1965_ = lean_nat_add(v_size_1941_, v___x_1964_);
lean_inc(v_bkt_1959_);
lean_inc(v_size_1941_);
v___x_1966_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1966_, 0, v_a_1921_);
lean_ctor_set(v___x_1966_, 1, v_size_1941_);
lean_ctor_set(v___x_1966_, 2, v_bkt_1959_);
v_buckets_x27_1967_ = lean_array_uset(v_buckets_1942_, v___x_1958_, v___x_1966_);
v___x_1968_ = lean_unsigned_to_nat(4u);
v___x_1969_ = lean_nat_mul(v_size_x27_1965_, v___x_1968_);
v___x_1970_ = lean_unsigned_to_nat(3u);
v___x_1971_ = lean_nat_div(v___x_1969_, v___x_1970_);
lean_dec(v___x_1969_);
v___x_1972_ = lean_array_get_size(v_buckets_x27_1967_);
v___x_1973_ = lean_nat_dec_le(v___x_1971_, v___x_1972_);
lean_dec(v___x_1971_);
if (v___x_1973_ == 0)
{
lean_object* v_val_1974_; lean_object* v___x_1976_; 
v_val_1974_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(v_buckets_x27_1967_);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 1, v_val_1974_);
lean_ctor_set(v___x_1962_, 0, v_size_x27_1965_);
v___x_1976_ = v___x_1962_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v_size_x27_1965_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v_val_1974_);
v___x_1976_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
v___y_1932_ = v___x_1976_;
v___y_1933_ = v_size_1941_;
goto v___jp_1931_;
}
}
else
{
lean_object* v___x_1979_; 
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 1, v_buckets_x27_1967_);
lean_ctor_set(v___x_1962_, 0, v_size_x27_1965_);
v___x_1979_ = v___x_1962_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_size_x27_1965_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_buckets_x27_1967_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
v___y_1932_ = v___x_1979_;
v___y_1933_ = v_size_1941_;
goto v___jp_1931_;
}
}
}
}
v___jp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 0, v___y_1932_);
v___x_1935_ = v___x_1929_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___y_1932_);
lean_ctor_set(v_reuseFailAlloc_1940_, 1, v_directions_1927_);
v___x_1935_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
lean_object* v___x_1936_; lean_object* v___x_1938_; 
v___x_1936_ = lean_st_ref_put(v_a_1912_, v___x_1935_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v___y_1933_);
v___x_1938_ = v___x_1923_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___y_1933_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
}
}
}
}
else
{
lean_object* v_a_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1994_; 
v_a_1987_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1989_ = v___x_1920_;
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_a_1987_);
lean_dec(v___x_1920_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1994_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1992_; 
if (v_isShared_1990_ == 0)
{
v___x_1992_ = v___x_1989_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_a_1987_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg___boxed(lean_object* v_e_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
v_res_2004_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_1995_, v_a_1996_, v_a_1997_, v_a_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec(v_a_2000_);
lean_dec_ref(v_a_1999_);
lean_dec(v_a_1998_);
lean_dec_ref(v_a_1997_);
lean_dec(v_a_1996_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(lean_object* v_e_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_){
_start:
{
lean_object* v___x_2018_; 
v___x_2018_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_2005_, v_a_2006_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_);
return v___x_2018_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___boxed(lean_object* v_e_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v_res_2032_; 
v_res_2032_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar(v_e_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
lean_dec(v_a_2030_);
lean_dec_ref(v_a_2029_);
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
lean_dec(v_a_2026_);
lean_dec_ref(v_a_2025_);
lean_dec(v_a_2024_);
lean_dec_ref(v_a_2023_);
lean_dec(v_a_2022_);
lean_dec(v_a_2021_);
lean_dec(v_a_2020_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(lean_object* v_00_u03b2_2033_, lean_object* v_a_2034_, lean_object* v_x_2035_){
_start:
{
lean_object* v___x_2036_; 
v___x_2036_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_2034_, v_x_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___boxed(lean_object* v_00_u03b2_2037_, lean_object* v_a_2038_, lean_object* v_x_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0(v_00_u03b2_2037_, v_a_2038_, v_x_2039_);
lean_dec(v_x_2039_);
lean_dec_ref(v_a_2038_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1(lean_object* v_00_u03b2_2041_, lean_object* v_data_2042_){
_start:
{
lean_object* v___x_2043_; 
v___x_2043_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1___redArg(v_data_2042_);
return v___x_2043_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1(lean_object* v_00_u03b2_2044_, lean_object* v_i_2045_, lean_object* v_source_2046_, lean_object* v_target_2047_){
_start:
{
lean_object* v___x_2048_; 
v___x_2048_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(v_i_2045_, v_source_2046_, v_target_2047_);
return v___x_2048_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2049_, lean_object* v_x_2050_, lean_object* v_x_2051_){
_start:
{
lean_object* v___x_2052_; 
v___x_2052_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_x_2050_, v_x_2051_);
return v___x_2052_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(lean_object* v_x_2053_, lean_object* v_x_2054_){
_start:
{
if (!lean_is_scalar(v_x_2054_))
{
lean_object* v_key_2055_; lean_object* v_value_2056_; lean_object* v_tail_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2080_; 
v_key_2055_ = lean_ctor_get(v_x_2054_, 0);
v_value_2056_ = lean_ctor_get(v_x_2054_, 1);
v_tail_2057_ = lean_ctor_get(v_x_2054_, 2);
v_isSharedCheck_2080_ = !lean_is_exclusive(v_x_2054_);
if (v_isSharedCheck_2080_ == 0)
{
v___x_2059_ = v_x_2054_;
v_isShared_2060_ = v_isSharedCheck_2080_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_tail_2057_);
lean_inc(v_value_2056_);
lean_inc(v_key_2055_);
lean_dec(v_x_2054_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2080_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2061_; uint64_t v___x_2062_; uint64_t v___x_2063_; uint64_t v___x_2064_; uint64_t v_fold_2065_; uint64_t v___x_2066_; uint64_t v___x_2067_; uint64_t v___x_2068_; size_t v___x_2069_; size_t v___x_2070_; size_t v___x_2071_; size_t v___x_2072_; size_t v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2076_; 
v___x_2061_ = lean_array_get_size(v_x_2053_);
v___x_2062_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_key_2055_);
v___x_2063_ = 32ULL;
v___x_2064_ = lean_uint64_shift_right(v___x_2062_, v___x_2063_);
v_fold_2065_ = lean_uint64_xor(v___x_2062_, v___x_2064_);
v___x_2066_ = 16ULL;
v___x_2067_ = lean_uint64_shift_right(v_fold_2065_, v___x_2066_);
v___x_2068_ = lean_uint64_xor(v_fold_2065_, v___x_2067_);
v___x_2069_ = lean_uint64_to_usize(v___x_2068_);
v___x_2070_ = lean_usize_of_nat(v___x_2061_);
v___x_2071_ = ((size_t)1ULL);
v___x_2072_ = lean_usize_sub(v___x_2070_, v___x_2071_);
v___x_2073_ = lean_usize_land(v___x_2069_, v___x_2072_);
v___x_2074_ = lean_array_uget_borrowed(v_x_2053_, v___x_2073_);
lean_inc(v___x_2074_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 2, v___x_2074_);
v___x_2076_ = v___x_2059_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v_key_2055_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v_value_2056_);
lean_ctor_set(v_reuseFailAlloc_2079_, 2, v___x_2074_);
v___x_2076_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
lean_object* v___x_2077_; 
v___x_2077_ = lean_array_uset(v_x_2053_, v___x_2073_, v___x_2076_);
v_x_2053_ = v___x_2077_;
v_x_2054_ = v_tail_2057_;
goto _start;
}
}
}
else
{
return v_x_2053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(lean_object* v_i_2081_, lean_object* v_source_2082_, lean_object* v_target_2083_){
_start:
{
lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = lean_array_get_size(v_source_2082_);
v___x_2085_ = lean_nat_dec_lt(v_i_2081_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_dec_ref(v_source_2082_);
lean_dec(v_i_2081_);
return v_target_2083_;
}
else
{
lean_object* v_xs_2086_; lean_object* v_es_2087_; lean_object* v___x_2088_; lean_object* v_source_2089_; lean_object* v_target_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; 
v_xs_2086_ = lean_ensure_exclusive_array(v_source_2082_);
v_es_2087_ = lean_array_fget_borrowed(v_xs_2086_, v_i_2081_);
v___x_2088_ = lean_box(0);
v_source_2089_ = lean_array_fset_exclusive_no_dec(v_xs_2086_, v_i_2081_, v___x_2088_);
v_target_2090_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_target_2083_, v_es_2087_);
v___x_2091_ = lean_unsigned_to_nat(1u);
v___x_2092_ = lean_nat_add(v_i_2081_, v___x_2091_);
lean_dec(v_i_2081_);
v_i_2081_ = v___x_2092_;
v_source_2082_ = v_source_2089_;
v_target_2083_ = v_target_2090_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(lean_object* v_data_2094_){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v_nbuckets_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2095_ = lean_array_get_size(v_data_2094_);
v___x_2096_ = lean_unsigned_to_nat(2u);
v_nbuckets_2097_ = lean_nat_mul(v___x_2095_, v___x_2096_);
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = lean_box(0);
v___x_2100_ = lean_mk_array(v_nbuckets_2097_, v___x_2099_);
v___x_2101_ = lean_array_propagate_mark(v_data_2094_, v___x_2100_);
v___x_2102_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v___x_2098_, v_data_2094_, v___x_2101_);
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(lean_object* v_a_2103_, lean_object* v_x_2104_){
_start:
{
if (!lean_is_scalar(v_x_2104_))
{
lean_object* v_key_2106_; lean_object* v_value_2107_; lean_object* v_tail_2108_; uint8_t v___x_2109_; 
v_key_2106_ = lean_ctor_get(v_x_2104_, 0);
v_value_2107_ = lean_ctor_get(v_x_2104_, 1);
v_tail_2108_ = lean_ctor_get(v_x_2104_, 2);
v___x_2109_ = l_Int_Internal_Linear_instBEqPoly_beq(v_key_2106_, v_a_2103_);
if (v___x_2109_ == 0)
{
v_x_2104_ = v_tail_2108_;
goto _start;
}
else
{
lean_object* v___x_2111_; 
lean_inc(v_value_2107_);
v___x_2111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2111_, 0, v_value_2107_);
return v___x_2111_;
}
}
else
{
lean_object* v___x_2105_; 
v___x_2105_ = lean_box(0);
return v___x_2105_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg___boxed(lean_object* v_a_2112_, lean_object* v_x_2113_){
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2112_, v_x_2113_);
lean_dec(v_x_2113_);
lean_dec_ref(v_a_2112_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(lean_object* v_lin_2115_, lean_object* v_a_2116_){
_start:
{
lean_object* v___x_2118_; lean_object* v_vars_2119_; lean_object* v_directions_2120_; lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2173_; 
v___x_2118_ = lean_st_ref_take(v_a_2116_);
v_vars_2119_ = lean_ctor_get(v___x_2118_, 0);
v_directions_2120_ = lean_ctor_get(v___x_2118_, 1);
v_isSharedCheck_2173_ = !lean_is_exclusive(v___x_2118_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2122_ = v___x_2118_;
v_isShared_2123_ = v_isSharedCheck_2173_;
goto v_resetjp_2121_;
}
else
{
lean_inc(v_directions_2120_);
lean_inc(v_vars_2119_);
lean_dec(v___x_2118_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2173_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v_size_2132_; lean_object* v_buckets_2133_; lean_object* v___x_2134_; uint64_t v___x_2135_; uint64_t v___x_2136_; uint64_t v___x_2137_; uint64_t v_fold_2138_; uint64_t v___x_2139_; uint64_t v___x_2140_; uint64_t v___x_2141_; size_t v___x_2142_; size_t v___x_2143_; size_t v___x_2144_; size_t v___x_2145_; size_t v___x_2146_; lean_object* v_bkt_2147_; lean_object* v___x_2148_; 
v_size_2132_ = lean_ctor_get(v_directions_2120_, 0);
v_buckets_2133_ = lean_ctor_get(v_directions_2120_, 1);
v___x_2134_ = lean_array_get_size(v_buckets_2133_);
v___x_2135_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_lin_2115_);
v___x_2136_ = 32ULL;
v___x_2137_ = lean_uint64_shift_right(v___x_2135_, v___x_2136_);
v_fold_2138_ = lean_uint64_xor(v___x_2135_, v___x_2137_);
v___x_2139_ = 16ULL;
v___x_2140_ = lean_uint64_shift_right(v_fold_2138_, v___x_2139_);
v___x_2141_ = lean_uint64_xor(v_fold_2138_, v___x_2140_);
v___x_2142_ = lean_uint64_to_usize(v___x_2141_);
v___x_2143_ = lean_usize_of_nat(v___x_2134_);
v___x_2144_ = ((size_t)1ULL);
v___x_2145_ = lean_usize_sub(v___x_2143_, v___x_2144_);
v___x_2146_ = lean_usize_land(v___x_2142_, v___x_2145_);
v_bkt_2147_ = lean_array_uget_borrowed(v_buckets_2133_, v___x_2146_);
v___x_2148_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_lin_2115_, v_bkt_2147_);
if (!lean_is_scalar(v___x_2148_))
{
lean_object* v_val_2172_; 
lean_dec_ref(v_lin_2115_);
v_val_2172_ = lean_ctor_get(v___x_2148_, 0);
lean_inc(v_val_2172_);
lean_dec_ref_known(v___x_2148_, 1);
v___y_2125_ = v_directions_2120_;
v___y_2126_ = v_val_2172_;
goto v___jp_2124_;
}
else
{
lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2169_; 
lean_inc_ref(v_buckets_2133_);
lean_inc(v_size_2132_);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_directions_2120_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; lean_object* v_unused_2171_; 
v_unused_2170_ = lean_ctor_get(v_directions_2120_, 1);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_directions_2120_, 0);
lean_dec(v_unused_2171_);
v___x_2150_ = v_directions_2120_;
v_isShared_2151_ = v_isSharedCheck_2169_;
goto v_resetjp_2149_;
}
else
{
lean_dec(v_directions_2120_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2169_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2152_; lean_object* v_size_x27_2153_; lean_object* v___x_2154_; lean_object* v_buckets_x27_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; uint8_t v___x_2161_; 
v___x_2152_ = lean_unsigned_to_nat(1u);
v_size_x27_2153_ = lean_nat_add(v_size_2132_, v___x_2152_);
lean_inc(v_bkt_2147_);
lean_inc(v_size_2132_);
v___x_2154_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2154_, 0, v_lin_2115_);
lean_ctor_set(v___x_2154_, 1, v_size_2132_);
lean_ctor_set(v___x_2154_, 2, v_bkt_2147_);
v_buckets_x27_2155_ = lean_array_uset(v_buckets_2133_, v___x_2146_, v___x_2154_);
v___x_2156_ = lean_unsigned_to_nat(4u);
v___x_2157_ = lean_nat_mul(v_size_x27_2153_, v___x_2156_);
v___x_2158_ = lean_unsigned_to_nat(3u);
v___x_2159_ = lean_nat_div(v___x_2157_, v___x_2158_);
lean_dec(v___x_2157_);
v___x_2160_ = lean_array_get_size(v_buckets_x27_2155_);
v___x_2161_ = lean_nat_dec_le(v___x_2159_, v___x_2160_);
lean_dec(v___x_2159_);
if (v___x_2161_ == 0)
{
lean_object* v_val_2162_; lean_object* v___x_2164_; 
v_val_2162_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_buckets_x27_2155_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 1, v_val_2162_);
lean_ctor_set(v___x_2150_, 0, v_size_x27_2153_);
v___x_2164_ = v___x_2150_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v_size_x27_2153_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v_val_2162_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
v___y_2125_ = v___x_2164_;
v___y_2126_ = v_size_2132_;
goto v___jp_2124_;
}
}
else
{
lean_object* v___x_2167_; 
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 1, v_buckets_x27_2155_);
lean_ctor_set(v___x_2150_, 0, v_size_x27_2153_);
v___x_2167_ = v___x_2150_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v_size_x27_2153_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_buckets_x27_2155_);
v___x_2167_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
v___y_2125_ = v___x_2167_;
v___y_2126_ = v_size_2132_;
goto v___jp_2124_;
}
}
}
}
v___jp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2123_ == 0)
{
lean_ctor_set(v___x_2122_, 1, v___y_2125_);
v___x_2128_ = v___x_2122_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v_vars_2119_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v___y_2125_);
v___x_2128_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; 
v___x_2129_ = lean_st_ref_put(v_a_2116_, v___x_2128_);
v___x_2130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2130_, 0, v___y_2126_);
return v___x_2130_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg___boxed(lean_object* v_lin_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_){
_start:
{
lean_object* v_res_2177_; 
v_res_2177_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2174_, v_a_2175_);
lean_dec(v_a_2175_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(lean_object* v_lin_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2178_, v_a_2179_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___boxed(lean_object* v_lin_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_){
_start:
{
lean_object* v_res_2205_; 
v_res_2205_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(v_lin_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_);
lean_dec(v_a_2203_);
lean_dec_ref(v_a_2202_);
lean_dec(v_a_2201_);
lean_dec_ref(v_a_2200_);
lean_dec(v_a_2199_);
lean_dec_ref(v_a_2198_);
lean_dec(v_a_2197_);
lean_dec_ref(v_a_2196_);
lean_dec(v_a_2195_);
lean_dec(v_a_2194_);
lean_dec(v_a_2193_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(lean_object* v_00_u03b2_2206_, lean_object* v_a_2207_, lean_object* v_x_2208_){
_start:
{
lean_object* v___x_2209_; 
v___x_2209_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2207_, v_x_2208_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___boxed(lean_object* v_00_u03b2_2210_, lean_object* v_a_2211_, lean_object* v_x_2212_){
_start:
{
lean_object* v_res_2213_; 
v_res_2213_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(v_00_u03b2_2210_, v_a_2211_, v_x_2212_);
lean_dec(v_x_2212_);
lean_dec_ref(v_a_2211_);
return v_res_2213_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1(lean_object* v_00_u03b2_2214_, lean_object* v_data_2215_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_data_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1(lean_object* v_00_u03b2_2217_, lean_object* v_i_2218_, lean_object* v_source_2219_, lean_object* v_target_2220_){
_start:
{
lean_object* v___x_2221_; 
v___x_2221_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v_i_2218_, v_source_2219_, v_target_2220_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2222_, lean_object* v_x_2223_, lean_object* v_x_2224_){
_start:
{
lean_object* v___x_2225_; 
v___x_2225_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_x_2223_, v_x_2224_);
return v___x_2225_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(lean_object* v_k_2226_, lean_object* v_t_2227_){
_start:
{
if (!lean_is_scalar(v_t_2227_))
{
lean_object* v_k_2228_; lean_object* v_l_2229_; lean_object* v_r_2230_; uint8_t v___x_2231_; 
v_k_2228_ = lean_ctor_get(v_t_2227_, 1);
v_l_2229_ = lean_ctor_get(v_t_2227_, 3);
v_r_2230_ = lean_ctor_get(v_t_2227_, 4);
v___x_2231_ = lean_nat_dec_lt(v_k_2226_, v_k_2228_);
if (v___x_2231_ == 0)
{
uint8_t v___x_2232_; 
v___x_2232_ = lean_nat_dec_eq(v_k_2226_, v_k_2228_);
if (v___x_2232_ == 0)
{
v_t_2227_ = v_r_2230_;
goto _start;
}
else
{
return v___x_2232_;
}
}
else
{
v_t_2227_ = v_l_2229_;
goto _start;
}
}
else
{
uint8_t v___x_2235_; 
v___x_2235_ = 0;
return v___x_2235_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg___boxed(lean_object* v_k_2236_, lean_object* v_t_2237_){
_start:
{
uint8_t v_res_2238_; lean_object* v_r_2239_; 
v_res_2238_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2236_, v_t_2237_);
lean_dec(v_t_2237_);
lean_dec(v_k_2236_);
v_r_2239_ = lean_box(v_res_2238_);
return v_r_2239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(lean_object* v_e_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
lean_object* v_e_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v_t_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___y_2315_; lean_object* v___y_2316_; lean_object* v___y_2317_; uint8_t v___x_2489_; 
v___x_2489_ = l_Lean_Expr_hasExprMVar(v_e_2265_);
if (v___x_2489_ == 0)
{
lean_inc_ref(v_e_2265_);
v_t_2306_ = v_e_2265_;
v___y_2307_ = v___y_2266_;
v___y_2308_ = v___y_2267_;
v___y_2309_ = v___y_2268_;
v___y_2310_ = v___y_2269_;
v___y_2311_ = v___y_2270_;
v___y_2312_ = v___y_2271_;
v___y_2313_ = v___y_2272_;
v___y_2314_ = v___y_2273_;
v___y_2315_ = v___y_2274_;
v___y_2316_ = v___y_2275_;
v___y_2317_ = v___y_2276_;
goto v___jp_2305_;
}
else
{
lean_object* v___x_2490_; 
lean_inc_ref(v_e_2265_);
v___x_2490_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2265_, v___y_2274_);
if (lean_ptr_tag(v___x_2490_) == 0)
{
lean_object* v_a_2491_; 
v_a_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2491_);
lean_dec_ref_known(v___x_2490_, 1);
v_t_2306_ = v_a_2491_;
v___y_2307_ = v___y_2266_;
v___y_2308_ = v___y_2267_;
v___y_2309_ = v___y_2268_;
v___y_2310_ = v___y_2269_;
v___y_2311_ = v___y_2270_;
v___y_2312_ = v___y_2271_;
v___y_2313_ = v___y_2272_;
v___y_2314_ = v___y_2273_;
v___y_2315_ = v___y_2274_;
v___y_2316_ = v___y_2275_;
v___y_2317_ = v___y_2276_;
goto v___jp_2305_;
}
else
{
lean_object* v_a_2492_; lean_object* v___x_2494_; uint8_t v_isShared_2495_; uint8_t v_isSharedCheck_2499_; 
lean_dec_ref(v_e_2265_);
v_a_2492_ = lean_ctor_get(v___x_2490_, 0);
v_isSharedCheck_2499_ = !lean_is_exclusive(v___x_2490_);
if (v_isSharedCheck_2499_ == 0)
{
v___x_2494_ = v___x_2490_;
v_isShared_2495_ = v_isSharedCheck_2499_;
goto v_resetjp_2493_;
}
else
{
lean_inc(v_a_2492_);
lean_dec(v___x_2490_);
v___x_2494_ = lean_box(0);
v_isShared_2495_ = v_isSharedCheck_2499_;
goto v_resetjp_2493_;
}
v_resetjp_2493_:
{
lean_object* v___x_2497_; 
if (v_isShared_2495_ == 0)
{
v___x_2497_ = v___x_2494_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_a_2492_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
return v___x_2497_;
}
}
}
}
v___jp_2278_:
{
lean_object* v___x_2287_; 
v___x_2287_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
if (lean_ptr_tag(v___x_2287_) == 0)
{
lean_object* v_a_2288_; lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2296_; 
v_a_2288_ = lean_ctor_get(v___x_2287_, 0);
v_isSharedCheck_2296_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2296_ == 0)
{
v___x_2290_ = v___x_2287_;
v_isShared_2291_ = v_isSharedCheck_2296_;
goto v_resetjp_2289_;
}
else
{
lean_inc(v_a_2288_);
lean_dec(v___x_2287_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2296_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v___x_2292_; lean_object* v___x_2294_; 
v___x_2292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2292_, 0, v_a_2288_);
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 0, v___x_2292_);
v___x_2294_ = v___x_2290_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v___x_2292_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
return v___x_2294_;
}
}
}
else
{
lean_object* v_a_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2304_; 
v_a_2297_ = lean_ctor_get(v___x_2287_, 0);
v_isSharedCheck_2304_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2304_ == 0)
{
v___x_2299_ = v___x_2287_;
v_isShared_2300_ = v_isSharedCheck_2304_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_a_2297_);
lean_dec(v___x_2287_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2304_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v___x_2302_; 
if (v_isShared_2300_ == 0)
{
v___x_2302_ = v___x_2299_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v_a_2297_);
v___x_2302_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
return v___x_2302_;
}
}
}
}
v___jp_2305_:
{
lean_object* v___x_2318_; uint8_t v___x_2319_; 
v___x_2318_ = l_Lean_Expr_cleanupAnnotations(v_t_2306_);
lean_dec_ref(v_t_2306_);
v___x_2319_ = l_Lean_Expr_isApp(v___x_2318_);
if (v___x_2319_ == 0)
{
lean_dec_ref(v___x_2318_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2320_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2318_);
v___x_2321_ = l_Lean_Expr_isApp(v___x_2320_);
if (v___x_2321_ == 0)
{
lean_dec_ref(v___x_2320_);
lean_dec_ref(v___x_2318_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2322_; uint8_t v___x_2323_; 
v___x_2322_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2320_);
v___x_2323_ = l_Lean_Expr_isApp(v___x_2322_);
if (v___x_2323_ == 0)
{
lean_dec_ref(v___x_2322_);
lean_dec_ref(v___x_2320_);
lean_dec_ref(v___x_2318_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v_arg_2324_; lean_object* v_arg_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v_arg_2324_ = lean_ctor_get(v___x_2318_, 1);
lean_inc_ref(v_arg_2324_);
lean_dec_ref(v___x_2318_);
v_arg_2325_ = lean_ctor_get(v___x_2320_, 1);
lean_inc_ref(v_arg_2325_);
lean_dec_ref(v___x_2320_);
v___x_2326_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2322_);
v___x_2327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2));
v___x_2328_ = l_Lean_Expr_isConstOf(v___x_2326_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_object* v___x_2329_; uint8_t v___x_2330_; 
v___x_2329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5));
v___x_2330_ = l_Lean_Expr_isConstOf(v___x_2326_, v___x_2329_);
if (v___x_2330_ == 0)
{
uint8_t v___x_2331_; 
v___x_2331_ = l_Lean_Expr_isApp(v___x_2326_);
if (v___x_2331_ == 0)
{
lean_dec_ref(v___x_2326_);
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v___x_2322_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2332_; uint8_t v___x_2333_; 
v___x_2332_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2326_);
lean_dec_ref(v___x_2326_);
v___x_2333_ = l_Lean_Expr_isApp(v___x_2332_);
if (v___x_2333_ == 0)
{
lean_dec_ref(v___x_2332_);
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v___x_2322_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2334_; uint8_t v___x_2335_; 
v___x_2334_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2332_);
lean_dec_ref(v___x_2332_);
v___x_2335_ = l_Lean_Expr_isApp(v___x_2334_);
if (v___x_2335_ == 0)
{
lean_dec_ref(v___x_2334_);
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v___x_2322_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v_arg_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; uint8_t v___x_2339_; 
v_arg_2336_ = lean_ctor_get(v___x_2322_, 1);
lean_inc_ref(v_arg_2336_);
lean_dec_ref(v___x_2322_);
v___x_2337_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2334_);
lean_dec_ref(v___x_2334_);
v___x_2338_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8));
v___x_2339_ = l_Lean_Expr_isConstOf(v___x_2337_, v___x_2338_);
if (v___x_2339_ == 0)
{
lean_object* v___x_2340_; uint8_t v___x_2341_; 
v___x_2340_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11));
v___x_2341_ = l_Lean_Expr_isConstOf(v___x_2337_, v___x_2340_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; uint8_t v___x_2343_; 
v___x_2342_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14));
v___x_2343_ = l_Lean_Expr_isConstOf(v___x_2337_, v___x_2342_);
lean_dec_ref(v___x_2337_);
if (v___x_2343_ == 0)
{
lean_dec_ref(v_arg_2336_);
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2344_; 
v___x_2344_ = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_2336_, v___y_2315_);
if (lean_ptr_tag(v___x_2344_) == 0)
{
lean_object* v_a_2345_; uint8_t v___x_2346_; 
v_a_2345_ = lean_ctor_get(v___x_2344_, 0);
lean_inc(v_a_2345_);
lean_dec_ref_known(v___x_2344_, 1);
v___x_2346_ = lean_unbox(v_a_2345_);
lean_dec(v_a_2345_);
if (v___x_2346_ == 0)
{
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2347_; 
lean_dec_ref(v_e_2265_);
v___x_2347_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2325_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2347_) == 0)
{
lean_object* v_a_2348_; lean_object* v___x_2349_; 
v_a_2348_ = lean_ctor_get(v___x_2347_, 0);
lean_inc(v_a_2348_);
lean_dec_ref_known(v___x_2347_, 1);
v___x_2349_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2324_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2349_) == 0)
{
lean_object* v_a_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2358_; 
v_a_2350_ = lean_ctor_get(v___x_2349_, 0);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2349_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2352_ = v___x_2349_;
v_isShared_2353_ = v_isSharedCheck_2358_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_a_2350_);
lean_dec(v___x_2349_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2358_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v___x_2354_; lean_object* v___x_2356_; 
v___x_2354_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2354_, 0, v_a_2348_);
lean_ctor_set(v___x_2354_, 1, v_a_2350_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 0, v___x_2354_);
v___x_2356_ = v___x_2352_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v___x_2354_);
v___x_2356_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
return v___x_2356_;
}
}
}
else
{
lean_dec(v_a_2348_);
return v___x_2349_;
}
}
else
{
lean_dec_ref(v_arg_2324_);
return v___x_2347_;
}
}
}
else
{
lean_object* v_a_2359_; lean_object* v___x_2361_; uint8_t v_isShared_2362_; uint8_t v_isSharedCheck_2366_; 
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v_e_2265_);
v_a_2359_ = lean_ctor_get(v___x_2344_, 0);
v_isSharedCheck_2366_ = !lean_is_exclusive(v___x_2344_);
if (v_isSharedCheck_2366_ == 0)
{
v___x_2361_ = v___x_2344_;
v_isShared_2362_ = v_isSharedCheck_2366_;
goto v_resetjp_2360_;
}
else
{
lean_inc(v_a_2359_);
lean_dec(v___x_2344_);
v___x_2361_ = lean_box(0);
v_isShared_2362_ = v_isSharedCheck_2366_;
goto v_resetjp_2360_;
}
v_resetjp_2360_:
{
lean_object* v___x_2364_; 
if (v_isShared_2362_ == 0)
{
v___x_2364_ = v___x_2361_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_a_2359_);
v___x_2364_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
return v___x_2364_;
}
}
}
}
}
else
{
lean_object* v___x_2367_; 
lean_dec_ref(v___x_2337_);
v___x_2367_ = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_arg_2336_, v___y_2315_);
if (lean_ptr_tag(v___x_2367_) == 0)
{
lean_object* v_a_2368_; uint8_t v___x_2369_; 
v_a_2368_ = lean_ctor_get(v___x_2367_, 0);
lean_inc(v_a_2368_);
lean_dec_ref_known(v___x_2367_, 1);
v___x_2369_ = lean_unbox(v_a_2368_);
lean_dec(v_a_2368_);
if (v___x_2369_ == 0)
{
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2370_; 
lean_dec_ref(v_e_2265_);
v___x_2370_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2325_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2370_) == 0)
{
lean_object* v_a_2371_; lean_object* v___x_2372_; 
v_a_2371_ = lean_ctor_get(v___x_2370_, 0);
lean_inc(v_a_2371_);
lean_dec_ref_known(v___x_2370_, 1);
v___x_2372_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2324_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2372_) == 0)
{
lean_object* v_a_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2381_; 
v_a_2373_ = lean_ctor_get(v___x_2372_, 0);
v_isSharedCheck_2381_ = !lean_is_exclusive(v___x_2372_);
if (v_isSharedCheck_2381_ == 0)
{
v___x_2375_ = v___x_2372_;
v_isShared_2376_ = v_isSharedCheck_2381_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_a_2373_);
lean_dec(v___x_2372_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2381_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v___x_2377_; lean_object* v___x_2379_; 
v___x_2377_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2377_, 0, v_a_2371_);
lean_ctor_set(v___x_2377_, 1, v_a_2373_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 0, v___x_2377_);
v___x_2379_ = v___x_2375_;
goto v_reusejp_2378_;
}
else
{
lean_object* v_reuseFailAlloc_2380_; 
v_reuseFailAlloc_2380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2380_, 0, v___x_2377_);
v___x_2379_ = v_reuseFailAlloc_2380_;
goto v_reusejp_2378_;
}
v_reusejp_2378_:
{
return v___x_2379_;
}
}
}
else
{
lean_dec(v_a_2371_);
return v___x_2372_;
}
}
else
{
lean_dec_ref(v_arg_2324_);
return v___x_2370_;
}
}
}
else
{
lean_object* v_a_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2389_; 
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v_e_2265_);
v_a_2382_ = lean_ctor_get(v___x_2367_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v___x_2367_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2384_ = v___x_2367_;
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_a_2382_);
lean_dec(v___x_2367_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2387_; 
if (v_isShared_2385_ == 0)
{
v___x_2387_ = v___x_2384_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_a_2382_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
}
}
else
{
lean_object* v___x_2390_; 
lean_dec_ref(v___x_2337_);
v___x_2390_ = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_2336_, v___y_2315_);
if (lean_ptr_tag(v___x_2390_) == 0)
{
lean_object* v_a_2391_; uint8_t v___x_2392_; 
v_a_2391_ = lean_ctor_get(v___x_2390_, 0);
lean_inc(v_a_2391_);
lean_dec_ref_known(v___x_2390_, 1);
v___x_2392_ = lean_unbox(v_a_2391_);
lean_dec(v_a_2391_);
if (v___x_2392_ == 0)
{
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2393_; 
lean_inc_ref(v_arg_2325_);
v___x_2393_ = l_Lean_Meta_getIntValue_x3f(v_arg_2325_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2393_) == 0)
{
lean_object* v_a_2394_; 
v_a_2394_ = lean_ctor_get(v___x_2393_, 0);
lean_inc(v_a_2394_);
lean_dec_ref_known(v___x_2393_, 1);
if (!lean_is_scalar(v_a_2394_))
{
lean_object* v_val_2416_; lean_object* v___x_2417_; 
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_e_2265_);
v_val_2416_ = lean_ctor_get(v_a_2394_, 0);
lean_inc(v_val_2416_);
lean_dec_ref_known(v_a_2394_, 1);
v___x_2417_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2324_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2417_) == 0)
{
lean_object* v_a_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2426_; 
v_a_2418_ = lean_ctor_get(v___x_2417_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v___x_2417_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2420_ = v___x_2417_;
v_isShared_2421_ = v_isSharedCheck_2426_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_a_2418_);
lean_dec(v___x_2417_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2426_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v___x_2422_; lean_object* v___x_2424_; 
v___x_2422_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2422_, 0, v_val_2416_);
lean_ctor_set(v___x_2422_, 1, v_a_2418_);
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 0, v___x_2422_);
v___x_2424_ = v___x_2420_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2422_);
v___x_2424_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
return v___x_2424_;
}
}
}
else
{
lean_dec(v_val_2416_);
return v___x_2417_;
}
}
else
{
lean_object* v___x_2395_; 
v___x_2395_ = l_Lean_Meta_getIntValue_x3f(v_arg_2324_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2395_) == 0)
{
lean_object* v_a_2396_; 
v_a_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_a_2396_);
lean_dec_ref_known(v___x_2395_, 1);
if (!lean_is_scalar(v_a_2396_))
{
lean_object* v_val_2397_; lean_object* v___x_2398_; 
lean_dec_ref(v_e_2265_);
v_val_2397_ = lean_ctor_get(v_a_2396_, 0);
lean_inc(v_val_2397_);
lean_dec_ref_known(v_a_2396_, 1);
v___x_2398_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2325_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2398_) == 0)
{
lean_object* v_a_2399_; lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2407_; 
v_a_2399_ = lean_ctor_get(v___x_2398_, 0);
v_isSharedCheck_2407_ = !lean_is_exclusive(v___x_2398_);
if (v_isSharedCheck_2407_ == 0)
{
v___x_2401_ = v___x_2398_;
v_isShared_2402_ = v_isSharedCheck_2407_;
goto v_resetjp_2400_;
}
else
{
lean_inc(v_a_2399_);
lean_dec(v___x_2398_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2407_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
lean_object* v___x_2403_; lean_object* v___x_2405_; 
v___x_2403_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2403_, 0, v_a_2399_);
lean_ctor_set(v___x_2403_, 1, v_val_2397_);
if (v_isShared_2402_ == 0)
{
lean_ctor_set(v___x_2401_, 0, v___x_2403_);
v___x_2405_ = v___x_2401_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2403_);
v___x_2405_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
return v___x_2405_;
}
}
}
else
{
lean_dec(v_val_2397_);
return v___x_2398_;
}
}
else
{
lean_dec_ref(v_arg_2325_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
}
else
{
lean_object* v_a_2408_; lean_object* v___x_2410_; uint8_t v_isShared_2411_; uint8_t v_isSharedCheck_2415_; 
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_e_2265_);
v_a_2408_ = lean_ctor_get(v___x_2395_, 0);
v_isSharedCheck_2415_ = !lean_is_exclusive(v___x_2395_);
if (v_isSharedCheck_2415_ == 0)
{
v___x_2410_ = v___x_2395_;
v_isShared_2411_ = v_isSharedCheck_2415_;
goto v_resetjp_2409_;
}
else
{
lean_inc(v_a_2408_);
lean_dec(v___x_2395_);
v___x_2410_ = lean_box(0);
v_isShared_2411_ = v_isSharedCheck_2415_;
goto v_resetjp_2409_;
}
v_resetjp_2409_:
{
lean_object* v___x_2413_; 
if (v_isShared_2411_ == 0)
{
v___x_2413_ = v___x_2410_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2414_; 
v_reuseFailAlloc_2414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2414_, 0, v_a_2408_);
v___x_2413_ = v_reuseFailAlloc_2414_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
return v___x_2413_;
}
}
}
}
}
else
{
lean_object* v_a_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2434_; 
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v_e_2265_);
v_a_2427_ = lean_ctor_get(v___x_2393_, 0);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___x_2393_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2429_ = v___x_2393_;
v_isShared_2430_ = v_isSharedCheck_2434_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_a_2427_);
lean_dec(v___x_2393_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2434_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v___x_2432_; 
if (v_isShared_2430_ == 0)
{
v___x_2432_ = v___x_2429_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v_a_2427_);
v___x_2432_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
return v___x_2432_;
}
}
}
}
}
else
{
lean_object* v_a_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2442_; 
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v_e_2265_);
v_a_2435_ = lean_ctor_get(v___x_2390_, 0);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2390_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2437_ = v___x_2390_;
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_a_2435_);
lean_dec(v___x_2390_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2442_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
lean_object* v___x_2440_; 
if (v_isShared_2438_ == 0)
{
v___x_2440_ = v___x_2437_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_a_2435_);
v___x_2440_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
return v___x_2440_;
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
lean_object* v___x_2443_; 
lean_dec_ref(v___x_2326_);
lean_dec_ref(v_arg_2325_);
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v___x_2322_);
lean_inc_ref(v_e_2265_);
v___x_2443_ = l_Lean_Meta_getIntValue_x3f(v_e_2265_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2443_) == 0)
{
lean_object* v_a_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2459_; 
v_a_2444_ = lean_ctor_get(v___x_2443_, 0);
v_isSharedCheck_2459_ = !lean_is_exclusive(v___x_2443_);
if (v_isSharedCheck_2459_ == 0)
{
v___x_2446_ = v___x_2443_;
v_isShared_2447_ = v_isSharedCheck_2459_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_a_2444_);
lean_dec(v___x_2443_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2459_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
if (lean_obj_tag(v_a_2444_) == 1)
{
lean_object* v_val_2448_; lean_object* v___x_2450_; uint8_t v_isShared_2451_; uint8_t v_isSharedCheck_2458_; 
lean_dec_ref(v_e_2265_);
v_val_2448_ = lean_ctor_get(v_a_2444_, 0);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_a_2444_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2450_ = v_a_2444_;
v_isShared_2451_ = v_isSharedCheck_2458_;
goto v_resetjp_2449_;
}
else
{
lean_inc(v_val_2448_);
lean_dec(v_a_2444_);
v___x_2450_ = lean_box(0);
v_isShared_2451_ = v_isSharedCheck_2458_;
goto v_resetjp_2449_;
}
v_resetjp_2449_:
{
lean_object* v___x_2453_; 
if (v_isShared_2451_ == 0)
{
lean_ctor_set_tag(v___x_2450_, 0);
v___x_2453_ = v___x_2450_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v_val_2448_);
v___x_2453_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
lean_object* v___x_2455_; 
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 0, v___x_2453_);
v___x_2455_ = v___x_2446_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2456_; 
v_reuseFailAlloc_2456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2456_, 0, v___x_2453_);
v___x_2455_ = v_reuseFailAlloc_2456_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
return v___x_2455_;
}
}
}
}
else
{
lean_del_object(v___x_2446_);
lean_dec(v_a_2444_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
}
}
else
{
lean_object* v_a_2460_; lean_object* v___x_2462_; uint8_t v_isShared_2463_; uint8_t v_isSharedCheck_2467_; 
lean_dec_ref(v_e_2265_);
v_a_2460_ = lean_ctor_get(v___x_2443_, 0);
v_isSharedCheck_2467_ = !lean_is_exclusive(v___x_2443_);
if (v_isSharedCheck_2467_ == 0)
{
v___x_2462_ = v___x_2443_;
v_isShared_2463_ = v_isSharedCheck_2467_;
goto v_resetjp_2461_;
}
else
{
lean_inc(v_a_2460_);
lean_dec(v___x_2443_);
v___x_2462_ = lean_box(0);
v_isShared_2463_ = v_isSharedCheck_2467_;
goto v_resetjp_2461_;
}
v_resetjp_2461_:
{
lean_object* v___x_2465_; 
if (v_isShared_2463_ == 0)
{
v___x_2465_ = v___x_2462_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v_a_2460_);
v___x_2465_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
return v___x_2465_;
}
}
}
}
}
else
{
lean_object* v___x_2468_; 
lean_dec_ref(v___x_2326_);
lean_dec_ref(v___x_2322_);
v___x_2468_ = l_Lean_Meta_Structural_isInstNegInt___redArg(v_arg_2325_, v___y_2315_);
if (lean_ptr_tag(v___x_2468_) == 0)
{
lean_object* v_a_2469_; uint8_t v___x_2470_; 
v_a_2469_ = lean_ctor_get(v___x_2468_, 0);
lean_inc(v_a_2469_);
lean_dec_ref_known(v___x_2468_, 1);
v___x_2470_ = lean_unbox(v_a_2469_);
lean_dec(v_a_2469_);
if (v___x_2470_ == 0)
{
lean_dec_ref(v_arg_2324_);
v_e_2279_ = v_e_2265_;
v___y_2280_ = v___y_2307_;
v___y_2281_ = v___y_2312_;
v___y_2282_ = v___y_2313_;
v___y_2283_ = v___y_2314_;
v___y_2284_ = v___y_2315_;
v___y_2285_ = v___y_2316_;
v___y_2286_ = v___y_2317_;
goto v___jp_2278_;
}
else
{
lean_object* v___x_2471_; 
lean_dec_ref(v_e_2265_);
v___x_2471_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2324_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
if (lean_ptr_tag(v___x_2471_) == 0)
{
lean_object* v_a_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2480_; 
v_a_2472_ = lean_ctor_get(v___x_2471_, 0);
v_isSharedCheck_2480_ = !lean_is_exclusive(v___x_2471_);
if (v_isSharedCheck_2480_ == 0)
{
v___x_2474_ = v___x_2471_;
v_isShared_2475_ = v_isSharedCheck_2480_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_a_2472_);
lean_dec(v___x_2471_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2480_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v___x_2476_; lean_object* v___x_2478_; 
v___x_2476_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2476_, 0, v_a_2472_);
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 0, v___x_2476_);
v___x_2478_ = v___x_2474_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2476_);
v___x_2478_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
return v___x_2478_;
}
}
}
else
{
return v___x_2471_;
}
}
}
else
{
lean_object* v_a_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2488_; 
lean_dec_ref(v_arg_2324_);
lean_dec_ref(v_e_2265_);
v_a_2481_ = lean_ctor_get(v___x_2468_, 0);
v_isSharedCheck_2488_ = !lean_is_exclusive(v___x_2468_);
if (v_isSharedCheck_2488_ == 0)
{
v___x_2483_ = v___x_2468_;
v_isShared_2484_ = v_isSharedCheck_2488_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_a_2481_);
lean_dec(v___x_2468_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2488_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v___x_2486_; 
if (v_isShared_2484_ == 0)
{
v___x_2486_ = v___x_2483_;
goto v_reusejp_2485_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v_a_2481_);
v___x_2486_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2485_;
}
v_reusejp_2485_:
{
return v___x_2486_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___boxed(lean_object* v_e_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_){
_start:
{
lean_object* v_res_2513_; 
v_res_2513_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_);
lean_dec(v___y_2511_);
lean_dec_ref(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec_ref(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec(v___y_2502_);
lean_dec(v___y_2501_);
return v_res_2513_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(lean_object* v_k_2514_, lean_object* v_v_2515_, lean_object* v_t_2516_){
_start:
{
if (!lean_is_scalar(v_t_2516_))
{
lean_object* v_size_2517_; lean_object* v_k_2518_; lean_object* v_v_2519_; lean_object* v_l_2520_; lean_object* v_r_2521_; lean_object* v___x_2523_; uint8_t v_isShared_2524_; uint8_t v_isSharedCheck_2802_; 
v_size_2517_ = lean_ctor_get(v_t_2516_, 0);
v_k_2518_ = lean_ctor_get(v_t_2516_, 1);
v_v_2519_ = lean_ctor_get(v_t_2516_, 2);
v_l_2520_ = lean_ctor_get(v_t_2516_, 3);
v_r_2521_ = lean_ctor_get(v_t_2516_, 4);
v_isSharedCheck_2802_ = !lean_is_exclusive(v_t_2516_);
if (v_isSharedCheck_2802_ == 0)
{
v___x_2523_ = v_t_2516_;
v_isShared_2524_ = v_isSharedCheck_2802_;
goto v_resetjp_2522_;
}
else
{
lean_inc(v_r_2521_);
lean_inc(v_l_2520_);
lean_inc(v_v_2519_);
lean_inc(v_k_2518_);
lean_inc(v_size_2517_);
lean_dec(v_t_2516_);
v___x_2523_ = lean_box(0);
v_isShared_2524_ = v_isSharedCheck_2802_;
goto v_resetjp_2522_;
}
v_resetjp_2522_:
{
uint8_t v___x_2525_; 
v___x_2525_ = lean_nat_dec_lt(v_k_2514_, v_k_2518_);
if (v___x_2525_ == 0)
{
uint8_t v___x_2526_; 
v___x_2526_ = lean_nat_dec_eq(v_k_2514_, v_k_2518_);
if (v___x_2526_ == 0)
{
lean_object* v_impl_2527_; lean_object* v___x_2528_; 
lean_dec(v_size_2517_);
v_impl_2527_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2514_, v_v_2515_, v_r_2521_);
v___x_2528_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2520_))
{
lean_object* v_size_2529_; lean_object* v_size_2530_; lean_object* v_k_2531_; lean_object* v_v_2532_; lean_object* v_l_2533_; lean_object* v_r_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; uint8_t v___x_2537_; 
v_size_2529_ = lean_ctor_get(v_l_2520_, 0);
v_size_2530_ = lean_ctor_get(v_impl_2527_, 0);
v_k_2531_ = lean_ctor_get(v_impl_2527_, 1);
v_v_2532_ = lean_ctor_get(v_impl_2527_, 2);
v_l_2533_ = lean_ctor_get(v_impl_2527_, 3);
lean_inc(v_l_2533_);
v_r_2534_ = lean_ctor_get(v_impl_2527_, 4);
v___x_2535_ = lean_unsigned_to_nat(3u);
v___x_2536_ = lean_nat_mul(v___x_2535_, v_size_2529_);
v___x_2537_ = lean_nat_dec_lt(v___x_2536_, v_size_2530_);
lean_dec(v___x_2536_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2541_; 
lean_dec(v_l_2533_);
v___x_2538_ = lean_nat_add(v___x_2528_, v_size_2529_);
v___x_2539_ = lean_nat_add(v___x_2538_, v_size_2530_);
lean_dec(v___x_2538_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v_impl_2527_);
lean_ctor_set(v___x_2523_, 0, v___x_2539_);
v___x_2541_ = v___x_2523_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v___x_2539_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2542_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2542_, 3, v_l_2520_);
lean_ctor_set(v_reuseFailAlloc_2542_, 4, v_impl_2527_);
v___x_2541_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
return v___x_2541_;
}
}
else
{
lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2606_; 
lean_inc(v_r_2534_);
lean_inc(v_v_2532_);
lean_inc(v_k_2531_);
lean_inc(v_size_2530_);
v_isSharedCheck_2606_ = !lean_is_exclusive(v_impl_2527_);
if (v_isSharedCheck_2606_ == 0)
{
lean_object* v_unused_2607_; lean_object* v_unused_2608_; lean_object* v_unused_2609_; lean_object* v_unused_2610_; lean_object* v_unused_2611_; 
v_unused_2607_ = lean_ctor_get(v_impl_2527_, 4);
lean_dec(v_unused_2607_);
v_unused_2608_ = lean_ctor_get(v_impl_2527_, 3);
lean_dec(v_unused_2608_);
v_unused_2609_ = lean_ctor_get(v_impl_2527_, 2);
lean_dec(v_unused_2609_);
v_unused_2610_ = lean_ctor_get(v_impl_2527_, 1);
lean_dec(v_unused_2610_);
v_unused_2611_ = lean_ctor_get(v_impl_2527_, 0);
lean_dec(v_unused_2611_);
v___x_2544_ = v_impl_2527_;
v_isShared_2545_ = v_isSharedCheck_2606_;
goto v_resetjp_2543_;
}
else
{
lean_dec(v_impl_2527_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2606_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
lean_object* v_size_2546_; lean_object* v_k_2547_; lean_object* v_v_2548_; lean_object* v_l_2549_; lean_object* v_r_2550_; lean_object* v_size_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; uint8_t v___x_2554_; 
v_size_2546_ = lean_ctor_get(v_l_2533_, 0);
v_k_2547_ = lean_ctor_get(v_l_2533_, 1);
v_v_2548_ = lean_ctor_get(v_l_2533_, 2);
v_l_2549_ = lean_ctor_get(v_l_2533_, 3);
v_r_2550_ = lean_ctor_get(v_l_2533_, 4);
v_size_2551_ = lean_ctor_get(v_r_2534_, 0);
v___x_2552_ = lean_unsigned_to_nat(2u);
v___x_2553_ = lean_nat_mul(v___x_2552_, v_size_2551_);
v___x_2554_ = lean_nat_dec_lt(v_size_2546_, v___x_2553_);
lean_dec(v___x_2553_);
if (v___x_2554_ == 0)
{
lean_object* v___x_2556_; uint8_t v_isShared_2557_; uint8_t v_isSharedCheck_2582_; 
lean_inc(v_r_2550_);
lean_inc(v_l_2549_);
lean_inc(v_v_2548_);
lean_inc(v_k_2547_);
v_isSharedCheck_2582_ = !lean_is_exclusive(v_l_2533_);
if (v_isSharedCheck_2582_ == 0)
{
lean_object* v_unused_2583_; lean_object* v_unused_2584_; lean_object* v_unused_2585_; lean_object* v_unused_2586_; lean_object* v_unused_2587_; 
v_unused_2583_ = lean_ctor_get(v_l_2533_, 4);
lean_dec(v_unused_2583_);
v_unused_2584_ = lean_ctor_get(v_l_2533_, 3);
lean_dec(v_unused_2584_);
v_unused_2585_ = lean_ctor_get(v_l_2533_, 2);
lean_dec(v_unused_2585_);
v_unused_2586_ = lean_ctor_get(v_l_2533_, 1);
lean_dec(v_unused_2586_);
v_unused_2587_ = lean_ctor_get(v_l_2533_, 0);
lean_dec(v_unused_2587_);
v___x_2556_ = v_l_2533_;
v_isShared_2557_ = v_isSharedCheck_2582_;
goto v_resetjp_2555_;
}
else
{
lean_dec(v_l_2533_);
v___x_2556_ = lean_box(0);
v_isShared_2557_ = v_isSharedCheck_2582_;
goto v_resetjp_2555_;
}
v_resetjp_2555_:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2563_; lean_object* v___y_2572_; 
v___x_2558_ = lean_nat_add(v___x_2528_, v_size_2529_);
v___x_2559_ = lean_nat_add(v___x_2558_, v_size_2530_);
lean_dec(v_size_2530_);
if (!lean_is_scalar(v_l_2549_))
{
lean_object* v_size_2580_; 
v_size_2580_ = lean_ctor_get(v_l_2549_, 0);
lean_inc(v_size_2580_);
v___y_2572_ = v_size_2580_;
goto v___jp_2571_;
}
else
{
lean_object* v___x_2581_; 
v___x_2581_ = lean_unsigned_to_nat(0u);
v___y_2572_ = v___x_2581_;
goto v___jp_2571_;
}
v___jp_2560_:
{
lean_object* v___x_2564_; lean_object* v___x_2566_; 
v___x_2564_ = lean_nat_add(v___y_2562_, v___y_2563_);
lean_dec(v___y_2563_);
lean_dec(v___y_2562_);
if (v_isShared_2557_ == 0)
{
lean_ctor_set(v___x_2556_, 4, v_r_2534_);
lean_ctor_set(v___x_2556_, 3, v_r_2550_);
lean_ctor_set(v___x_2556_, 2, v_v_2532_);
lean_ctor_set(v___x_2556_, 1, v_k_2531_);
lean_ctor_set(v___x_2556_, 0, v___x_2564_);
v___x_2566_ = v___x_2556_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2570_, 1, v_k_2531_);
lean_ctor_set(v_reuseFailAlloc_2570_, 2, v_v_2532_);
lean_ctor_set(v_reuseFailAlloc_2570_, 3, v_r_2550_);
lean_ctor_set(v_reuseFailAlloc_2570_, 4, v_r_2534_);
v___x_2566_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
lean_object* v___x_2568_; 
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 4, v___x_2566_);
lean_ctor_set(v___x_2544_, 3, v___y_2561_);
lean_ctor_set(v___x_2544_, 2, v_v_2548_);
lean_ctor_set(v___x_2544_, 1, v_k_2547_);
lean_ctor_set(v___x_2544_, 0, v___x_2559_);
v___x_2568_ = v___x_2544_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v___x_2559_);
lean_ctor_set(v_reuseFailAlloc_2569_, 1, v_k_2547_);
lean_ctor_set(v_reuseFailAlloc_2569_, 2, v_v_2548_);
lean_ctor_set(v_reuseFailAlloc_2569_, 3, v___y_2561_);
lean_ctor_set(v_reuseFailAlloc_2569_, 4, v___x_2566_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
}
v___jp_2571_:
{
lean_object* v___x_2573_; lean_object* v___x_2575_; 
v___x_2573_ = lean_nat_add(v___x_2558_, v___y_2572_);
lean_dec(v___y_2572_);
lean_dec(v___x_2558_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v_l_2549_);
lean_ctor_set(v___x_2523_, 0, v___x_2573_);
v___x_2575_ = v___x_2523_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v___x_2573_);
lean_ctor_set(v_reuseFailAlloc_2579_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2579_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2579_, 3, v_l_2520_);
lean_ctor_set(v_reuseFailAlloc_2579_, 4, v_l_2549_);
v___x_2575_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
lean_object* v___x_2576_; 
v___x_2576_ = lean_nat_add(v___x_2528_, v_size_2551_);
if (!lean_is_scalar(v_r_2550_))
{
lean_object* v_size_2577_; 
v_size_2577_ = lean_ctor_get(v_r_2550_, 0);
lean_inc(v_size_2577_);
v___y_2561_ = v___x_2575_;
v___y_2562_ = v___x_2576_;
v___y_2563_ = v_size_2577_;
goto v___jp_2560_;
}
else
{
lean_object* v___x_2578_; 
v___x_2578_ = lean_unsigned_to_nat(0u);
v___y_2561_ = v___x_2575_;
v___y_2562_ = v___x_2576_;
v___y_2563_ = v___x_2578_;
goto v___jp_2560_;
}
}
}
}
}
else
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2592_; 
lean_del_object(v___x_2523_);
v___x_2588_ = lean_nat_add(v___x_2528_, v_size_2529_);
v___x_2589_ = lean_nat_add(v___x_2588_, v_size_2530_);
lean_dec(v_size_2530_);
v___x_2590_ = lean_nat_add(v___x_2588_, v_size_2546_);
lean_dec(v___x_2588_);
lean_inc_ref(v_l_2520_);
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 4, v_l_2533_);
lean_ctor_set(v___x_2544_, 3, v_l_2520_);
lean_ctor_set(v___x_2544_, 2, v_v_2519_);
lean_ctor_set(v___x_2544_, 1, v_k_2518_);
lean_ctor_set(v___x_2544_, 0, v___x_2590_);
v___x_2592_ = v___x_2544_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v___x_2590_);
lean_ctor_set(v_reuseFailAlloc_2605_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2605_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2605_, 3, v_l_2520_);
lean_ctor_set(v_reuseFailAlloc_2605_, 4, v_l_2533_);
v___x_2592_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2599_; 
v_isSharedCheck_2599_ = !lean_is_exclusive(v_l_2520_);
if (v_isSharedCheck_2599_ == 0)
{
lean_object* v_unused_2600_; lean_object* v_unused_2601_; lean_object* v_unused_2602_; lean_object* v_unused_2603_; lean_object* v_unused_2604_; 
v_unused_2600_ = lean_ctor_get(v_l_2520_, 4);
lean_dec(v_unused_2600_);
v_unused_2601_ = lean_ctor_get(v_l_2520_, 3);
lean_dec(v_unused_2601_);
v_unused_2602_ = lean_ctor_get(v_l_2520_, 2);
lean_dec(v_unused_2602_);
v_unused_2603_ = lean_ctor_get(v_l_2520_, 1);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_l_2520_, 0);
lean_dec(v_unused_2604_);
v___x_2594_ = v_l_2520_;
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
else
{
lean_dec(v_l_2520_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2599_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2597_; 
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 4, v_r_2534_);
lean_ctor_set(v___x_2594_, 3, v___x_2592_);
lean_ctor_set(v___x_2594_, 2, v_v_2532_);
lean_ctor_set(v___x_2594_, 1, v_k_2531_);
lean_ctor_set(v___x_2594_, 0, v___x_2589_);
v___x_2597_ = v___x_2594_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2589_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v_k_2531_);
lean_ctor_set(v_reuseFailAlloc_2598_, 2, v_v_2532_);
lean_ctor_set(v_reuseFailAlloc_2598_, 3, v___x_2592_);
lean_ctor_set(v_reuseFailAlloc_2598_, 4, v_r_2534_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2612_; 
v_l_2612_ = lean_ctor_get(v_impl_2527_, 3);
lean_inc(v_l_2612_);
if (!lean_is_scalar(v_l_2612_))
{
lean_object* v_r_2613_; lean_object* v_k_2614_; lean_object* v_v_2615_; lean_object* v___x_2617_; uint8_t v_isShared_2618_; uint8_t v_isSharedCheck_2638_; 
v_r_2613_ = lean_ctor_get(v_impl_2527_, 4);
v_k_2614_ = lean_ctor_get(v_impl_2527_, 1);
v_v_2615_ = lean_ctor_get(v_impl_2527_, 2);
v_isSharedCheck_2638_ = !lean_is_exclusive(v_impl_2527_);
if (v_isSharedCheck_2638_ == 0)
{
lean_object* v_unused_2639_; lean_object* v_unused_2640_; 
v_unused_2639_ = lean_ctor_get(v_impl_2527_, 3);
lean_dec(v_unused_2639_);
v_unused_2640_ = lean_ctor_get(v_impl_2527_, 0);
lean_dec(v_unused_2640_);
v___x_2617_ = v_impl_2527_;
v_isShared_2618_ = v_isSharedCheck_2638_;
goto v_resetjp_2616_;
}
else
{
lean_inc(v_r_2613_);
lean_inc(v_v_2615_);
lean_inc(v_k_2614_);
lean_dec(v_impl_2527_);
v___x_2617_ = lean_box(0);
v_isShared_2618_ = v_isSharedCheck_2638_;
goto v_resetjp_2616_;
}
v_resetjp_2616_:
{
lean_object* v_k_2619_; lean_object* v_v_2620_; lean_object* v___x_2622_; uint8_t v_isShared_2623_; uint8_t v_isSharedCheck_2634_; 
v_k_2619_ = lean_ctor_get(v_l_2612_, 1);
v_v_2620_ = lean_ctor_get(v_l_2612_, 2);
v_isSharedCheck_2634_ = !lean_is_exclusive(v_l_2612_);
if (v_isSharedCheck_2634_ == 0)
{
lean_object* v_unused_2635_; lean_object* v_unused_2636_; lean_object* v_unused_2637_; 
v_unused_2635_ = lean_ctor_get(v_l_2612_, 4);
lean_dec(v_unused_2635_);
v_unused_2636_ = lean_ctor_get(v_l_2612_, 3);
lean_dec(v_unused_2636_);
v_unused_2637_ = lean_ctor_get(v_l_2612_, 0);
lean_dec(v_unused_2637_);
v___x_2622_ = v_l_2612_;
v_isShared_2623_ = v_isSharedCheck_2634_;
goto v_resetjp_2621_;
}
else
{
lean_inc(v_v_2620_);
lean_inc(v_k_2619_);
lean_dec(v_l_2612_);
v___x_2622_ = lean_box(0);
v_isShared_2623_ = v_isSharedCheck_2634_;
goto v_resetjp_2621_;
}
v_resetjp_2621_:
{
lean_object* v___x_2624_; lean_object* v___x_2626_; 
v___x_2624_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2613_, 2);
if (v_isShared_2623_ == 0)
{
lean_ctor_set(v___x_2622_, 4, v_r_2613_);
lean_ctor_set(v___x_2622_, 3, v_r_2613_);
lean_ctor_set(v___x_2622_, 2, v_v_2519_);
lean_ctor_set(v___x_2622_, 1, v_k_2518_);
lean_ctor_set(v___x_2622_, 0, v___x_2528_);
v___x_2626_ = v___x_2622_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2633_; 
v_reuseFailAlloc_2633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2633_, 0, v___x_2528_);
lean_ctor_set(v_reuseFailAlloc_2633_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2633_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2633_, 3, v_r_2613_);
lean_ctor_set(v_reuseFailAlloc_2633_, 4, v_r_2613_);
v___x_2626_ = v_reuseFailAlloc_2633_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
lean_object* v___x_2628_; 
lean_inc(v_r_2613_);
if (v_isShared_2618_ == 0)
{
lean_ctor_set(v___x_2617_, 3, v_r_2613_);
lean_ctor_set(v___x_2617_, 0, v___x_2528_);
v___x_2628_ = v___x_2617_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v___x_2528_);
lean_ctor_set(v_reuseFailAlloc_2632_, 1, v_k_2614_);
lean_ctor_set(v_reuseFailAlloc_2632_, 2, v_v_2615_);
lean_ctor_set(v_reuseFailAlloc_2632_, 3, v_r_2613_);
lean_ctor_set(v_reuseFailAlloc_2632_, 4, v_r_2613_);
v___x_2628_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
lean_object* v___x_2630_; 
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v___x_2628_);
lean_ctor_set(v___x_2523_, 3, v___x_2626_);
lean_ctor_set(v___x_2523_, 2, v_v_2620_);
lean_ctor_set(v___x_2523_, 1, v_k_2619_);
lean_ctor_set(v___x_2523_, 0, v___x_2624_);
v___x_2630_ = v___x_2523_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v___x_2624_);
lean_ctor_set(v_reuseFailAlloc_2631_, 1, v_k_2619_);
lean_ctor_set(v_reuseFailAlloc_2631_, 2, v_v_2620_);
lean_ctor_set(v_reuseFailAlloc_2631_, 3, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2631_, 4, v___x_2628_);
v___x_2630_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
return v___x_2630_;
}
}
}
}
}
}
else
{
lean_object* v_r_2641_; 
v_r_2641_ = lean_ctor_get(v_impl_2527_, 4);
lean_inc(v_r_2641_);
if (!lean_is_scalar(v_r_2641_))
{
lean_object* v_k_2642_; lean_object* v_v_2643_; lean_object* v___x_2645_; uint8_t v_isShared_2646_; uint8_t v_isSharedCheck_2654_; 
v_k_2642_ = lean_ctor_get(v_impl_2527_, 1);
v_v_2643_ = lean_ctor_get(v_impl_2527_, 2);
v_isSharedCheck_2654_ = !lean_is_exclusive(v_impl_2527_);
if (v_isSharedCheck_2654_ == 0)
{
lean_object* v_unused_2655_; lean_object* v_unused_2656_; lean_object* v_unused_2657_; 
v_unused_2655_ = lean_ctor_get(v_impl_2527_, 4);
lean_dec(v_unused_2655_);
v_unused_2656_ = lean_ctor_get(v_impl_2527_, 3);
lean_dec(v_unused_2656_);
v_unused_2657_ = lean_ctor_get(v_impl_2527_, 0);
lean_dec(v_unused_2657_);
v___x_2645_ = v_impl_2527_;
v_isShared_2646_ = v_isSharedCheck_2654_;
goto v_resetjp_2644_;
}
else
{
lean_inc(v_v_2643_);
lean_inc(v_k_2642_);
lean_dec(v_impl_2527_);
v___x_2645_ = lean_box(0);
v_isShared_2646_ = v_isSharedCheck_2654_;
goto v_resetjp_2644_;
}
v_resetjp_2644_:
{
lean_object* v___x_2647_; lean_object* v___x_2649_; 
v___x_2647_ = lean_unsigned_to_nat(3u);
if (v_isShared_2646_ == 0)
{
lean_ctor_set(v___x_2645_, 4, v_l_2612_);
lean_ctor_set(v___x_2645_, 2, v_v_2519_);
lean_ctor_set(v___x_2645_, 1, v_k_2518_);
lean_ctor_set(v___x_2645_, 0, v___x_2528_);
v___x_2649_ = v___x_2645_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v___x_2528_);
lean_ctor_set(v_reuseFailAlloc_2653_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2653_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2653_, 3, v_l_2612_);
lean_ctor_set(v_reuseFailAlloc_2653_, 4, v_l_2612_);
v___x_2649_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
lean_object* v___x_2651_; 
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v_r_2641_);
lean_ctor_set(v___x_2523_, 3, v___x_2649_);
lean_ctor_set(v___x_2523_, 2, v_v_2643_);
lean_ctor_set(v___x_2523_, 1, v_k_2642_);
lean_ctor_set(v___x_2523_, 0, v___x_2647_);
v___x_2651_ = v___x_2523_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_k_2642_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_v_2643_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v___x_2649_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_r_2641_);
v___x_2651_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
return v___x_2651_;
}
}
}
}
else
{
lean_object* v___x_2658_; lean_object* v___x_2660_; 
v___x_2658_ = lean_unsigned_to_nat(2u);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v_impl_2527_);
lean_ctor_set(v___x_2523_, 3, v_r_2641_);
lean_ctor_set(v___x_2523_, 0, v___x_2658_);
v___x_2660_ = v___x_2523_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v___x_2658_);
lean_ctor_set(v_reuseFailAlloc_2661_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2661_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2661_, 3, v_r_2641_);
lean_ctor_set(v_reuseFailAlloc_2661_, 4, v_impl_2527_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
}
}
}
else
{
lean_object* v___x_2663_; 
lean_dec(v_v_2519_);
lean_dec(v_k_2518_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 2, v_v_2515_);
lean_ctor_set(v___x_2523_, 1, v_k_2514_);
v___x_2663_ = v___x_2523_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v_size_2517_);
lean_ctor_set(v_reuseFailAlloc_2664_, 1, v_k_2514_);
lean_ctor_set(v_reuseFailAlloc_2664_, 2, v_v_2515_);
lean_ctor_set(v_reuseFailAlloc_2664_, 3, v_l_2520_);
lean_ctor_set(v_reuseFailAlloc_2664_, 4, v_r_2521_);
v___x_2663_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
return v___x_2663_;
}
}
}
else
{
lean_object* v_impl_2665_; lean_object* v___x_2666_; 
lean_dec(v_size_2517_);
v_impl_2665_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2514_, v_v_2515_, v_l_2520_);
v___x_2666_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2521_))
{
lean_object* v_size_2667_; lean_object* v_size_2668_; lean_object* v_k_2669_; lean_object* v_v_2670_; lean_object* v_l_2671_; lean_object* v_r_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; uint8_t v___x_2675_; 
v_size_2667_ = lean_ctor_get(v_r_2521_, 0);
v_size_2668_ = lean_ctor_get(v_impl_2665_, 0);
v_k_2669_ = lean_ctor_get(v_impl_2665_, 1);
v_v_2670_ = lean_ctor_get(v_impl_2665_, 2);
v_l_2671_ = lean_ctor_get(v_impl_2665_, 3);
v_r_2672_ = lean_ctor_get(v_impl_2665_, 4);
lean_inc(v_r_2672_);
v___x_2673_ = lean_unsigned_to_nat(3u);
v___x_2674_ = lean_nat_mul(v___x_2673_, v_size_2667_);
v___x_2675_ = lean_nat_dec_lt(v___x_2674_, v_size_2668_);
lean_dec(v___x_2674_);
if (v___x_2675_ == 0)
{
lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2679_; 
lean_dec(v_r_2672_);
v___x_2676_ = lean_nat_add(v___x_2666_, v_size_2668_);
v___x_2677_ = lean_nat_add(v___x_2676_, v_size_2667_);
lean_dec(v___x_2676_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 3, v_impl_2665_);
lean_ctor_set(v___x_2523_, 0, v___x_2677_);
v___x_2679_ = v___x_2523_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v___x_2677_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2680_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2680_, 3, v_impl_2665_);
lean_ctor_set(v_reuseFailAlloc_2680_, 4, v_r_2521_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
}
}
else
{
lean_object* v___x_2682_; uint8_t v_isShared_2683_; uint8_t v_isSharedCheck_2746_; 
lean_inc(v_l_2671_);
lean_inc(v_v_2670_);
lean_inc(v_k_2669_);
lean_inc(v_size_2668_);
v_isSharedCheck_2746_ = !lean_is_exclusive(v_impl_2665_);
if (v_isSharedCheck_2746_ == 0)
{
lean_object* v_unused_2747_; lean_object* v_unused_2748_; lean_object* v_unused_2749_; lean_object* v_unused_2750_; lean_object* v_unused_2751_; 
v_unused_2747_ = lean_ctor_get(v_impl_2665_, 4);
lean_dec(v_unused_2747_);
v_unused_2748_ = lean_ctor_get(v_impl_2665_, 3);
lean_dec(v_unused_2748_);
v_unused_2749_ = lean_ctor_get(v_impl_2665_, 2);
lean_dec(v_unused_2749_);
v_unused_2750_ = lean_ctor_get(v_impl_2665_, 1);
lean_dec(v_unused_2750_);
v_unused_2751_ = lean_ctor_get(v_impl_2665_, 0);
lean_dec(v_unused_2751_);
v___x_2682_ = v_impl_2665_;
v_isShared_2683_ = v_isSharedCheck_2746_;
goto v_resetjp_2681_;
}
else
{
lean_dec(v_impl_2665_);
v___x_2682_ = lean_box(0);
v_isShared_2683_ = v_isSharedCheck_2746_;
goto v_resetjp_2681_;
}
v_resetjp_2681_:
{
lean_object* v_size_2684_; lean_object* v_size_2685_; lean_object* v_k_2686_; lean_object* v_v_2687_; lean_object* v_l_2688_; lean_object* v_r_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; uint8_t v___x_2692_; 
v_size_2684_ = lean_ctor_get(v_l_2671_, 0);
v_size_2685_ = lean_ctor_get(v_r_2672_, 0);
v_k_2686_ = lean_ctor_get(v_r_2672_, 1);
v_v_2687_ = lean_ctor_get(v_r_2672_, 2);
v_l_2688_ = lean_ctor_get(v_r_2672_, 3);
v_r_2689_ = lean_ctor_get(v_r_2672_, 4);
v___x_2690_ = lean_unsigned_to_nat(2u);
v___x_2691_ = lean_nat_mul(v___x_2690_, v_size_2684_);
v___x_2692_ = lean_nat_dec_lt(v_size_2685_, v___x_2691_);
lean_dec(v___x_2691_);
if (v___x_2692_ == 0)
{
lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2721_; 
lean_inc(v_r_2689_);
lean_inc(v_l_2688_);
lean_inc(v_v_2687_);
lean_inc(v_k_2686_);
v_isSharedCheck_2721_ = !lean_is_exclusive(v_r_2672_);
if (v_isSharedCheck_2721_ == 0)
{
lean_object* v_unused_2722_; lean_object* v_unused_2723_; lean_object* v_unused_2724_; lean_object* v_unused_2725_; lean_object* v_unused_2726_; 
v_unused_2722_ = lean_ctor_get(v_r_2672_, 4);
lean_dec(v_unused_2722_);
v_unused_2723_ = lean_ctor_get(v_r_2672_, 3);
lean_dec(v_unused_2723_);
v_unused_2724_ = lean_ctor_get(v_r_2672_, 2);
lean_dec(v_unused_2724_);
v_unused_2725_ = lean_ctor_get(v_r_2672_, 1);
lean_dec(v_unused_2725_);
v_unused_2726_ = lean_ctor_get(v_r_2672_, 0);
lean_dec(v_unused_2726_);
v___x_2694_ = v_r_2672_;
v_isShared_2695_ = v_isSharedCheck_2721_;
goto v_resetjp_2693_;
}
else
{
lean_dec(v_r_2672_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2721_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___y_2699_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v___x_2709_; lean_object* v___y_2711_; 
v___x_2696_ = lean_nat_add(v___x_2666_, v_size_2668_);
lean_dec(v_size_2668_);
v___x_2697_ = lean_nat_add(v___x_2696_, v_size_2667_);
lean_dec(v___x_2696_);
v___x_2709_ = lean_nat_add(v___x_2666_, v_size_2684_);
if (!lean_is_scalar(v_l_2688_))
{
lean_object* v_size_2719_; 
v_size_2719_ = lean_ctor_get(v_l_2688_, 0);
lean_inc(v_size_2719_);
v___y_2711_ = v_size_2719_;
goto v___jp_2710_;
}
else
{
lean_object* v___x_2720_; 
v___x_2720_ = lean_unsigned_to_nat(0u);
v___y_2711_ = v___x_2720_;
goto v___jp_2710_;
}
v___jp_2698_:
{
lean_object* v___x_2702_; lean_object* v___x_2704_; 
v___x_2702_ = lean_nat_add(v___y_2700_, v___y_2701_);
lean_dec(v___y_2701_);
lean_dec(v___y_2700_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 4, v_r_2521_);
lean_ctor_set(v___x_2694_, 3, v_r_2689_);
lean_ctor_set(v___x_2694_, 2, v_v_2519_);
lean_ctor_set(v___x_2694_, 1, v_k_2518_);
lean_ctor_set(v___x_2694_, 0, v___x_2702_);
v___x_2704_ = v___x_2694_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v___x_2702_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2708_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2708_, 3, v_r_2689_);
lean_ctor_set(v_reuseFailAlloc_2708_, 4, v_r_2521_);
v___x_2704_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
lean_object* v___x_2706_; 
if (v_isShared_2683_ == 0)
{
lean_ctor_set(v___x_2682_, 4, v___x_2704_);
lean_ctor_set(v___x_2682_, 3, v___y_2699_);
lean_ctor_set(v___x_2682_, 2, v_v_2687_);
lean_ctor_set(v___x_2682_, 1, v_k_2686_);
lean_ctor_set(v___x_2682_, 0, v___x_2697_);
v___x_2706_ = v___x_2682_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v___x_2697_);
lean_ctor_set(v_reuseFailAlloc_2707_, 1, v_k_2686_);
lean_ctor_set(v_reuseFailAlloc_2707_, 2, v_v_2687_);
lean_ctor_set(v_reuseFailAlloc_2707_, 3, v___y_2699_);
lean_ctor_set(v_reuseFailAlloc_2707_, 4, v___x_2704_);
v___x_2706_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
return v___x_2706_;
}
}
}
v___jp_2710_:
{
lean_object* v___x_2712_; lean_object* v___x_2714_; 
v___x_2712_ = lean_nat_add(v___x_2709_, v___y_2711_);
lean_dec(v___y_2711_);
lean_dec(v___x_2709_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v_l_2688_);
lean_ctor_set(v___x_2523_, 3, v_l_2671_);
lean_ctor_set(v___x_2523_, 2, v_v_2670_);
lean_ctor_set(v___x_2523_, 1, v_k_2669_);
lean_ctor_set(v___x_2523_, 0, v___x_2712_);
v___x_2714_ = v___x_2523_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2718_; 
v_reuseFailAlloc_2718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2718_, 0, v___x_2712_);
lean_ctor_set(v_reuseFailAlloc_2718_, 1, v_k_2669_);
lean_ctor_set(v_reuseFailAlloc_2718_, 2, v_v_2670_);
lean_ctor_set(v_reuseFailAlloc_2718_, 3, v_l_2671_);
lean_ctor_set(v_reuseFailAlloc_2718_, 4, v_l_2688_);
v___x_2714_ = v_reuseFailAlloc_2718_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
lean_object* v___x_2715_; 
v___x_2715_ = lean_nat_add(v___x_2666_, v_size_2667_);
if (!lean_is_scalar(v_r_2689_))
{
lean_object* v_size_2716_; 
v_size_2716_ = lean_ctor_get(v_r_2689_, 0);
lean_inc(v_size_2716_);
v___y_2699_ = v___x_2714_;
v___y_2700_ = v___x_2715_;
v___y_2701_ = v_size_2716_;
goto v___jp_2698_;
}
else
{
lean_object* v___x_2717_; 
v___x_2717_ = lean_unsigned_to_nat(0u);
v___y_2699_ = v___x_2714_;
v___y_2700_ = v___x_2715_;
v___y_2701_ = v___x_2717_;
goto v___jp_2698_;
}
}
}
}
}
else
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2732_; 
lean_del_object(v___x_2523_);
v___x_2727_ = lean_nat_add(v___x_2666_, v_size_2668_);
lean_dec(v_size_2668_);
v___x_2728_ = lean_nat_add(v___x_2727_, v_size_2667_);
lean_dec(v___x_2727_);
v___x_2729_ = lean_nat_add(v___x_2666_, v_size_2667_);
v___x_2730_ = lean_nat_add(v___x_2729_, v_size_2685_);
lean_dec(v___x_2729_);
lean_inc_ref(v_r_2521_);
if (v_isShared_2683_ == 0)
{
lean_ctor_set(v___x_2682_, 4, v_r_2521_);
lean_ctor_set(v___x_2682_, 3, v_r_2672_);
lean_ctor_set(v___x_2682_, 2, v_v_2519_);
lean_ctor_set(v___x_2682_, 1, v_k_2518_);
lean_ctor_set(v___x_2682_, 0, v___x_2730_);
v___x_2732_ = v___x_2682_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v___x_2730_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2745_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2745_, 3, v_r_2672_);
lean_ctor_set(v_reuseFailAlloc_2745_, 4, v_r_2521_);
v___x_2732_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2739_; 
v_isSharedCheck_2739_ = !lean_is_exclusive(v_r_2521_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; lean_object* v_unused_2741_; lean_object* v_unused_2742_; lean_object* v_unused_2743_; lean_object* v_unused_2744_; 
v_unused_2740_ = lean_ctor_get(v_r_2521_, 4);
lean_dec(v_unused_2740_);
v_unused_2741_ = lean_ctor_get(v_r_2521_, 3);
lean_dec(v_unused_2741_);
v_unused_2742_ = lean_ctor_get(v_r_2521_, 2);
lean_dec(v_unused_2742_);
v_unused_2743_ = lean_ctor_get(v_r_2521_, 1);
lean_dec(v_unused_2743_);
v_unused_2744_ = lean_ctor_get(v_r_2521_, 0);
lean_dec(v_unused_2744_);
v___x_2734_ = v_r_2521_;
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
else
{
lean_dec(v_r_2521_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v___x_2737_; 
if (v_isShared_2735_ == 0)
{
lean_ctor_set(v___x_2734_, 4, v___x_2732_);
lean_ctor_set(v___x_2734_, 3, v_l_2671_);
lean_ctor_set(v___x_2734_, 2, v_v_2670_);
lean_ctor_set(v___x_2734_, 1, v_k_2669_);
lean_ctor_set(v___x_2734_, 0, v___x_2728_);
v___x_2737_ = v___x_2734_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2728_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_k_2669_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_v_2670_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_l_2671_);
lean_ctor_set(v_reuseFailAlloc_2738_, 4, v___x_2732_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2752_; 
v_l_2752_ = lean_ctor_get(v_impl_2665_, 3);
if (!lean_is_scalar(v_l_2752_))
{
lean_object* v_r_2753_; lean_object* v_k_2754_; lean_object* v_v_2755_; lean_object* v___x_2757_; uint8_t v_isShared_2758_; uint8_t v_isSharedCheck_2766_; 
lean_inc_ref(v_l_2752_);
v_r_2753_ = lean_ctor_get(v_impl_2665_, 4);
v_k_2754_ = lean_ctor_get(v_impl_2665_, 1);
v_v_2755_ = lean_ctor_get(v_impl_2665_, 2);
v_isSharedCheck_2766_ = !lean_is_exclusive(v_impl_2665_);
if (v_isSharedCheck_2766_ == 0)
{
lean_object* v_unused_2767_; lean_object* v_unused_2768_; 
v_unused_2767_ = lean_ctor_get(v_impl_2665_, 3);
lean_dec(v_unused_2767_);
v_unused_2768_ = lean_ctor_get(v_impl_2665_, 0);
lean_dec(v_unused_2768_);
v___x_2757_ = v_impl_2665_;
v_isShared_2758_ = v_isSharedCheck_2766_;
goto v_resetjp_2756_;
}
else
{
lean_inc(v_r_2753_);
lean_inc(v_v_2755_);
lean_inc(v_k_2754_);
lean_dec(v_impl_2665_);
v___x_2757_ = lean_box(0);
v_isShared_2758_ = v_isSharedCheck_2766_;
goto v_resetjp_2756_;
}
v_resetjp_2756_:
{
lean_object* v___x_2759_; lean_object* v___x_2761_; 
v___x_2759_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2753_);
if (v_isShared_2758_ == 0)
{
lean_ctor_set(v___x_2757_, 3, v_r_2753_);
lean_ctor_set(v___x_2757_, 2, v_v_2519_);
lean_ctor_set(v___x_2757_, 1, v_k_2518_);
lean_ctor_set(v___x_2757_, 0, v___x_2666_);
v___x_2761_ = v___x_2757_;
goto v_reusejp_2760_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2765_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2765_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2765_, 3, v_r_2753_);
lean_ctor_set(v_reuseFailAlloc_2765_, 4, v_r_2753_);
v___x_2761_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2760_;
}
v_reusejp_2760_:
{
lean_object* v___x_2763_; 
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v___x_2761_);
lean_ctor_set(v___x_2523_, 3, v_l_2752_);
lean_ctor_set(v___x_2523_, 2, v_v_2755_);
lean_ctor_set(v___x_2523_, 1, v_k_2754_);
lean_ctor_set(v___x_2523_, 0, v___x_2759_);
v___x_2763_ = v___x_2523_;
goto v_reusejp_2762_;
}
else
{
lean_object* v_reuseFailAlloc_2764_; 
v_reuseFailAlloc_2764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2764_, 0, v___x_2759_);
lean_ctor_set(v_reuseFailAlloc_2764_, 1, v_k_2754_);
lean_ctor_set(v_reuseFailAlloc_2764_, 2, v_v_2755_);
lean_ctor_set(v_reuseFailAlloc_2764_, 3, v_l_2752_);
lean_ctor_set(v_reuseFailAlloc_2764_, 4, v___x_2761_);
v___x_2763_ = v_reuseFailAlloc_2764_;
goto v_reusejp_2762_;
}
v_reusejp_2762_:
{
return v___x_2763_;
}
}
}
}
else
{
lean_object* v_r_2769_; 
v_r_2769_ = lean_ctor_get(v_impl_2665_, 4);
lean_inc(v_r_2769_);
if (!lean_is_scalar(v_r_2769_))
{
lean_object* v_k_2770_; lean_object* v_v_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2794_; 
lean_inc(v_l_2752_);
v_k_2770_ = lean_ctor_get(v_impl_2665_, 1);
v_v_2771_ = lean_ctor_get(v_impl_2665_, 2);
v_isSharedCheck_2794_ = !lean_is_exclusive(v_impl_2665_);
if (v_isSharedCheck_2794_ == 0)
{
lean_object* v_unused_2795_; lean_object* v_unused_2796_; lean_object* v_unused_2797_; 
v_unused_2795_ = lean_ctor_get(v_impl_2665_, 4);
lean_dec(v_unused_2795_);
v_unused_2796_ = lean_ctor_get(v_impl_2665_, 3);
lean_dec(v_unused_2796_);
v_unused_2797_ = lean_ctor_get(v_impl_2665_, 0);
lean_dec(v_unused_2797_);
v___x_2773_ = v_impl_2665_;
v_isShared_2774_ = v_isSharedCheck_2794_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_v_2771_);
lean_inc(v_k_2770_);
lean_dec(v_impl_2665_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2794_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v_k_2775_; lean_object* v_v_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2790_; 
v_k_2775_ = lean_ctor_get(v_r_2769_, 1);
v_v_2776_ = lean_ctor_get(v_r_2769_, 2);
v_isSharedCheck_2790_ = !lean_is_exclusive(v_r_2769_);
if (v_isSharedCheck_2790_ == 0)
{
lean_object* v_unused_2791_; lean_object* v_unused_2792_; lean_object* v_unused_2793_; 
v_unused_2791_ = lean_ctor_get(v_r_2769_, 4);
lean_dec(v_unused_2791_);
v_unused_2792_ = lean_ctor_get(v_r_2769_, 3);
lean_dec(v_unused_2792_);
v_unused_2793_ = lean_ctor_get(v_r_2769_, 0);
lean_dec(v_unused_2793_);
v___x_2778_ = v_r_2769_;
v_isShared_2779_ = v_isSharedCheck_2790_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_v_2776_);
lean_inc(v_k_2775_);
lean_dec(v_r_2769_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2790_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v___x_2780_; lean_object* v___x_2782_; 
v___x_2780_ = lean_unsigned_to_nat(3u);
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 4, v_l_2752_);
lean_ctor_set(v___x_2778_, 3, v_l_2752_);
lean_ctor_set(v___x_2778_, 2, v_v_2771_);
lean_ctor_set(v___x_2778_, 1, v_k_2770_);
lean_ctor_set(v___x_2778_, 0, v___x_2666_);
v___x_2782_ = v___x_2778_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_k_2770_);
lean_ctor_set(v_reuseFailAlloc_2789_, 2, v_v_2771_);
lean_ctor_set(v_reuseFailAlloc_2789_, 3, v_l_2752_);
lean_ctor_set(v_reuseFailAlloc_2789_, 4, v_l_2752_);
v___x_2782_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
lean_object* v___x_2784_; 
if (v_isShared_2774_ == 0)
{
lean_ctor_set(v___x_2773_, 4, v_l_2752_);
lean_ctor_set(v___x_2773_, 2, v_v_2519_);
lean_ctor_set(v___x_2773_, 1, v_k_2518_);
lean_ctor_set(v___x_2773_, 0, v___x_2666_);
v___x_2784_ = v___x_2773_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2788_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2788_, 3, v_l_2752_);
lean_ctor_set(v_reuseFailAlloc_2788_, 4, v_l_2752_);
v___x_2784_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
lean_object* v___x_2786_; 
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v___x_2784_);
lean_ctor_set(v___x_2523_, 3, v___x_2782_);
lean_ctor_set(v___x_2523_, 2, v_v_2776_);
lean_ctor_set(v___x_2523_, 1, v_k_2775_);
lean_ctor_set(v___x_2523_, 0, v___x_2780_);
v___x_2786_ = v___x_2523_;
goto v_reusejp_2785_;
}
else
{
lean_object* v_reuseFailAlloc_2787_; 
v_reuseFailAlloc_2787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2787_, 0, v___x_2780_);
lean_ctor_set(v_reuseFailAlloc_2787_, 1, v_k_2775_);
lean_ctor_set(v_reuseFailAlloc_2787_, 2, v_v_2776_);
lean_ctor_set(v_reuseFailAlloc_2787_, 3, v___x_2782_);
lean_ctor_set(v_reuseFailAlloc_2787_, 4, v___x_2784_);
v___x_2786_ = v_reuseFailAlloc_2787_;
goto v_reusejp_2785_;
}
v_reusejp_2785_:
{
return v___x_2786_;
}
}
}
}
}
}
else
{
lean_object* v___x_2798_; lean_object* v___x_2800_; 
v___x_2798_ = lean_unsigned_to_nat(2u);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 4, v_r_2769_);
lean_ctor_set(v___x_2523_, 3, v_impl_2665_);
lean_ctor_set(v___x_2523_, 0, v___x_2798_);
v___x_2800_ = v___x_2523_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v___x_2798_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v_k_2518_);
lean_ctor_set(v_reuseFailAlloc_2801_, 2, v_v_2519_);
lean_ctor_set(v_reuseFailAlloc_2801_, 3, v_impl_2665_);
lean_ctor_set(v_reuseFailAlloc_2801_, 4, v_r_2769_);
v___x_2800_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
return v___x_2800_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2803_; lean_object* v___x_2804_; 
v___x_2803_ = lean_unsigned_to_nat(1u);
v___x_2804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
lean_ctor_set(v___x_2804_, 1, v_k_2514_);
lean_ctor_set(v___x_2804_, 2, v_v_2515_);
lean_ctor_set(v___x_2804_, 3, v_t_2516_);
lean_ctor_set(v___x_2804_, 4, v_t_2516_);
return v___x_2804_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(lean_object* v_e_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_){
_start:
{
lean_object* v___x_2818_; 
v___x_2818_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_2805_, v_a_2814_);
if (lean_ptr_tag(v___x_2818_) == 0)
{
lean_object* v_a_2819_; lean_object* v___x_2821_; uint8_t v_isShared_2822_; uint8_t v_isSharedCheck_2949_; 
v_a_2819_ = lean_ctor_get(v___x_2818_, 0);
v_isSharedCheck_2949_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2949_ == 0)
{
v___x_2821_ = v___x_2818_;
v_isShared_2822_ = v_isSharedCheck_2949_;
goto v_resetjp_2820_;
}
else
{
lean_inc(v_a_2819_);
lean_dec(v___x_2818_);
v___x_2821_ = lean_box(0);
v_isShared_2822_ = v_isSharedCheck_2949_;
goto v_resetjp_2820_;
}
v_resetjp_2820_:
{
if (lean_obj_tag(v_a_2819_) == 1)
{
lean_object* v_val_2823_; lean_object* v_a_2824_; lean_object* v_b_2825_; uint8_t v_isEq_2826_; uint8_t v_isNat_2827_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v_fst_2853_; lean_object* v_snd_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; 
v_val_2823_ = lean_ctor_get(v_a_2819_, 0);
lean_inc(v_val_2823_);
lean_dec_ref_known(v_a_2819_, 1);
v_a_2824_ = lean_ctor_get(v_val_2823_, 0);
lean_inc_ref(v_a_2824_);
v_b_2825_ = lean_ctor_get(v_val_2823_, 1);
lean_inc_ref(v_b_2825_);
v_isEq_2826_ = lean_ctor_get_uint8(v_val_2823_, sizeof(void*)*2);
v_isNat_2827_ = lean_ctor_get_uint8(v_val_2823_, sizeof(void*)*2 + 1);
lean_dec(v_val_2823_);
if (v_isNat_2827_ == 0)
{
v_fst_2853_ = v_a_2824_;
v_snd_2854_ = v_b_2825_;
v___y_2855_ = v_a_2806_;
v___y_2856_ = v_a_2807_;
v___y_2857_ = v_a_2808_;
v___y_2858_ = v_a_2809_;
v___y_2859_ = v_a_2810_;
v___y_2860_ = v_a_2811_;
v___y_2861_ = v_a_2812_;
v___y_2862_ = v_a_2813_;
v___y_2863_ = v_a_2814_;
v___y_2864_ = v_a_2815_;
v___y_2865_ = v_a_2816_;
goto v___jp_2852_;
}
else
{
lean_object* v___x_2905_; 
v___x_2905_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_a_2824_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_);
if (lean_ptr_tag(v___x_2905_) == 0)
{
lean_object* v_a_2906_; lean_object* v___x_2907_; 
v_a_2906_ = lean_ctor_get(v___x_2905_, 0);
lean_inc(v_a_2906_);
lean_dec_ref_known(v___x_2905_, 1);
v___x_2907_ = l_Lean_Meta_Sym_shareCommon(v_a_2906_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_);
if (lean_ptr_tag(v___x_2907_) == 0)
{
lean_object* v_a_2908_; lean_object* v___x_2909_; 
v_a_2908_ = lean_ctor_get(v___x_2907_, 0);
lean_inc(v_a_2908_);
lean_dec_ref_known(v___x_2907_, 1);
v___x_2909_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_b_2825_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_);
if (lean_ptr_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; lean_object* v___x_2911_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v___x_2909_, 1);
v___x_2911_ = l_Lean_Meta_Sym_shareCommon(v_a_2910_, v_a_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_);
if (lean_ptr_tag(v___x_2911_) == 0)
{
lean_object* v_a_2912_; 
v_a_2912_ = lean_ctor_get(v___x_2911_, 0);
lean_inc(v_a_2912_);
lean_dec_ref_known(v___x_2911_, 1);
v_fst_2853_ = v_a_2908_;
v_snd_2854_ = v_a_2912_;
v___y_2855_ = v_a_2806_;
v___y_2856_ = v_a_2807_;
v___y_2857_ = v_a_2808_;
v___y_2858_ = v_a_2809_;
v___y_2859_ = v_a_2810_;
v___y_2860_ = v_a_2811_;
v___y_2861_ = v_a_2812_;
v___y_2862_ = v_a_2813_;
v___y_2863_ = v_a_2814_;
v___y_2864_ = v_a_2815_;
v___y_2865_ = v_a_2816_;
goto v___jp_2852_;
}
else
{
lean_object* v_a_2913_; lean_object* v___x_2915_; uint8_t v_isShared_2916_; uint8_t v_isSharedCheck_2920_; 
lean_dec(v_a_2908_);
lean_del_object(v___x_2821_);
v_a_2913_ = lean_ctor_get(v___x_2911_, 0);
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2911_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2915_ = v___x_2911_;
v_isShared_2916_ = v_isSharedCheck_2920_;
goto v_resetjp_2914_;
}
else
{
lean_inc(v_a_2913_);
lean_dec(v___x_2911_);
v___x_2915_ = lean_box(0);
v_isShared_2916_ = v_isSharedCheck_2920_;
goto v_resetjp_2914_;
}
v_resetjp_2914_:
{
lean_object* v___x_2918_; 
if (v_isShared_2916_ == 0)
{
v___x_2918_ = v___x_2915_;
goto v_reusejp_2917_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v_a_2913_);
v___x_2918_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2917_;
}
v_reusejp_2917_:
{
return v___x_2918_;
}
}
}
}
else
{
lean_object* v_a_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2928_; 
lean_dec(v_a_2908_);
lean_del_object(v___x_2821_);
v_a_2921_ = lean_ctor_get(v___x_2909_, 0);
v_isSharedCheck_2928_ = !lean_is_exclusive(v___x_2909_);
if (v_isSharedCheck_2928_ == 0)
{
v___x_2923_ = v___x_2909_;
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_a_2921_);
lean_dec(v___x_2909_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2928_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2926_; 
if (v_isShared_2924_ == 0)
{
v___x_2926_ = v___x_2923_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v_a_2921_);
v___x_2926_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
return v___x_2926_;
}
}
}
}
else
{
lean_object* v_a_2929_; lean_object* v___x_2931_; uint8_t v_isShared_2932_; uint8_t v_isSharedCheck_2936_; 
lean_dec_ref(v_b_2825_);
lean_del_object(v___x_2821_);
v_a_2929_ = lean_ctor_get(v___x_2907_, 0);
v_isSharedCheck_2936_ = !lean_is_exclusive(v___x_2907_);
if (v_isSharedCheck_2936_ == 0)
{
v___x_2931_ = v___x_2907_;
v_isShared_2932_ = v_isSharedCheck_2936_;
goto v_resetjp_2930_;
}
else
{
lean_inc(v_a_2929_);
lean_dec(v___x_2907_);
v___x_2931_ = lean_box(0);
v_isShared_2932_ = v_isSharedCheck_2936_;
goto v_resetjp_2930_;
}
v_resetjp_2930_:
{
lean_object* v___x_2934_; 
if (v_isShared_2932_ == 0)
{
v___x_2934_ = v___x_2931_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v_a_2929_);
v___x_2934_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
return v___x_2934_;
}
}
}
}
else
{
lean_object* v_a_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_2944_; 
lean_dec_ref(v_b_2825_);
lean_del_object(v___x_2821_);
v_a_2937_ = lean_ctor_get(v___x_2905_, 0);
v_isSharedCheck_2944_ = !lean_is_exclusive(v___x_2905_);
if (v_isSharedCheck_2944_ == 0)
{
v___x_2939_ = v___x_2905_;
v_isShared_2940_ = v_isSharedCheck_2944_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_a_2937_);
lean_dec(v___x_2905_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_2944_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v___x_2942_; 
if (v_isShared_2940_ == 0)
{
v___x_2942_ = v___x_2939_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v_a_2937_);
v___x_2942_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
return v___x_2942_;
}
}
}
}
v___jp_2828_:
{
if (v_isEq_2826_ == 0)
{
lean_object* v___x_2833_; 
lean_dec_ref(v___y_2830_);
if (v_isShared_2822_ == 0)
{
lean_ctor_set(v___x_2821_, 0, v___y_2831_);
v___x_2833_ = v___x_2821_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v___y_2831_);
v___x_2833_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
return v___x_2833_;
}
}
else
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v_a_2838_; lean_object* v___x_2840_; uint8_t v_isShared_2841_; uint8_t v_isSharedCheck_2851_; 
lean_del_object(v___x_2821_);
v___x_2835_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
v___x_2836_ = l_Int_Internal_Linear_Poly_mul(v___y_2830_, v___x_2835_);
v___x_2837_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2836_, v___y_2829_);
v_a_2838_ = lean_ctor_get(v___x_2837_, 0);
v_isSharedCheck_2851_ = !lean_is_exclusive(v___x_2837_);
if (v_isSharedCheck_2851_ == 0)
{
v___x_2840_ = v___x_2837_;
v_isShared_2841_ = v_isSharedCheck_2851_;
goto v_resetjp_2839_;
}
else
{
lean_inc(v_a_2838_);
lean_dec(v___x_2837_);
v___x_2840_ = lean_box(0);
v_isShared_2841_ = v_isSharedCheck_2851_;
goto v_resetjp_2839_;
}
v_resetjp_2839_:
{
uint8_t v___x_2842_; 
v___x_2842_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_a_2838_, v___y_2831_);
if (v___x_2842_ == 0)
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2846_; 
v___x_2843_ = lean_box(0);
v___x_2844_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_a_2838_, v___x_2843_, v___y_2831_);
if (v_isShared_2841_ == 0)
{
lean_ctor_set(v___x_2840_, 0, v___x_2844_);
v___x_2846_ = v___x_2840_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v___x_2844_);
v___x_2846_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
return v___x_2846_;
}
}
else
{
lean_object* v___x_2849_; 
lean_dec(v_a_2838_);
if (v_isShared_2841_ == 0)
{
lean_ctor_set(v___x_2840_, 0, v___y_2831_);
v___x_2849_ = v___x_2840_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___y_2831_);
v___x_2849_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
return v___x_2849_;
}
}
}
}
}
v___jp_2852_:
{
lean_object* v___x_2866_; 
v___x_2866_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_fst_2853_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
if (lean_ptr_tag(v___x_2866_) == 0)
{
lean_object* v_a_2867_; lean_object* v___x_2868_; 
v_a_2867_ = lean_ctor_get(v___x_2866_, 0);
lean_inc(v_a_2867_);
lean_dec_ref_known(v___x_2866_, 1);
v___x_2868_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_snd_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
if (lean_ptr_tag(v___x_2868_) == 0)
{
lean_object* v_a_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2888_; 
v_a_2869_ = lean_ctor_get(v___x_2868_, 0);
v_isSharedCheck_2888_ = !lean_is_exclusive(v___x_2868_);
if (v_isSharedCheck_2888_ == 0)
{
v___x_2871_ = v___x_2868_;
v_isShared_2872_ = v_isSharedCheck_2888_;
goto v_resetjp_2870_;
}
else
{
lean_inc(v_a_2869_);
lean_dec(v___x_2868_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2888_;
goto v_resetjp_2870_;
}
v_resetjp_2870_:
{
lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; 
v___x_2873_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2873_, 0, v_a_2867_);
lean_ctor_set(v___x_2873_, 1, v_a_2869_);
v___x_2874_ = l_Int_Internal_Linear_Expr_norm(v___x_2873_);
lean_dec_ref_known(v___x_2873_, 2);
v___x_2875_ = l_Int_Internal_Linear_Poly_getConst(v___x_2874_);
v___x_2876_ = lean_int_neg(v___x_2875_);
lean_dec(v___x_2875_);
v___x_2877_ = l_Int_Internal_Linear_Poly_addConst(v___x_2874_, v___x_2876_);
lean_dec(v___x_2876_);
if (lean_ptr_tag(v___x_2877_) == 0)
{
lean_object* v___x_2878_; lean_object* v___x_2880_; 
lean_dec_ref_known(v___x_2877_, 1);
lean_del_object(v___x_2821_);
v___x_2878_ = lean_box(1);
if (v_isShared_2872_ == 0)
{
lean_ctor_set(v___x_2871_, 0, v___x_2878_);
v___x_2880_ = v___x_2871_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2878_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
return v___x_2880_;
}
}
else
{
lean_object* v___x_2882_; lean_object* v_a_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; 
lean_del_object(v___x_2871_);
lean_inc_ref(v___x_2877_);
v___x_2882_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2877_, v___y_2855_);
v_a_2883_ = lean_ctor_get(v___x_2882_, 0);
lean_inc(v_a_2883_);
lean_dec_ref(v___x_2882_);
v___x_2884_ = lean_box(1);
v___x_2885_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_a_2883_, v___x_2884_);
if (v___x_2885_ == 0)
{
lean_object* v___x_2886_; lean_object* v___x_2887_; 
v___x_2886_ = lean_box(0);
v___x_2887_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_a_2883_, v___x_2886_, v___x_2884_);
v___y_2829_ = v___y_2855_;
v___y_2830_ = v___x_2877_;
v___y_2831_ = v___x_2887_;
goto v___jp_2828_;
}
else
{
lean_dec(v_a_2883_);
v___y_2829_ = v___y_2855_;
v___y_2830_ = v___x_2877_;
v___y_2831_ = v___x_2884_;
goto v___jp_2828_;
}
}
}
}
else
{
lean_object* v_a_2889_; lean_object* v___x_2891_; uint8_t v_isShared_2892_; uint8_t v_isSharedCheck_2896_; 
lean_dec(v_a_2867_);
lean_del_object(v___x_2821_);
v_a_2889_ = lean_ctor_get(v___x_2868_, 0);
v_isSharedCheck_2896_ = !lean_is_exclusive(v___x_2868_);
if (v_isSharedCheck_2896_ == 0)
{
v___x_2891_ = v___x_2868_;
v_isShared_2892_ = v_isSharedCheck_2896_;
goto v_resetjp_2890_;
}
else
{
lean_inc(v_a_2889_);
lean_dec(v___x_2868_);
v___x_2891_ = lean_box(0);
v_isShared_2892_ = v_isSharedCheck_2896_;
goto v_resetjp_2890_;
}
v_resetjp_2890_:
{
lean_object* v___x_2894_; 
if (v_isShared_2892_ == 0)
{
v___x_2894_ = v___x_2891_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_a_2889_);
v___x_2894_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
return v___x_2894_;
}
}
}
}
else
{
lean_object* v_a_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2904_; 
lean_dec_ref(v_snd_2854_);
lean_del_object(v___x_2821_);
v_a_2897_ = lean_ctor_get(v___x_2866_, 0);
v_isSharedCheck_2904_ = !lean_is_exclusive(v___x_2866_);
if (v_isSharedCheck_2904_ == 0)
{
v___x_2899_ = v___x_2866_;
v_isShared_2900_ = v_isSharedCheck_2904_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_a_2897_);
lean_dec(v___x_2866_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2904_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2902_; 
if (v_isShared_2900_ == 0)
{
v___x_2902_ = v___x_2899_;
goto v_reusejp_2901_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v_a_2897_);
v___x_2902_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2901_;
}
v_reusejp_2901_:
{
return v___x_2902_;
}
}
}
}
}
else
{
lean_object* v___x_2945_; lean_object* v___x_2947_; 
lean_dec(v_a_2819_);
v___x_2945_ = lean_box(1);
if (v_isShared_2822_ == 0)
{
lean_ctor_set(v___x_2821_, 0, v___x_2945_);
v___x_2947_ = v___x_2821_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___x_2945_);
v___x_2947_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
return v___x_2947_;
}
}
}
}
else
{
lean_object* v_a_2950_; lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_2957_; 
v_a_2950_ = lean_ctor_get(v___x_2818_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2818_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2952_ = v___x_2818_;
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
else
{
lean_inc(v_a_2950_);
lean_dec(v___x_2818_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_2957_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v___x_2955_; 
if (v_isShared_2953_ == 0)
{
v___x_2955_ = v___x_2952_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_a_2950_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed(lean_object* v_e_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_){
_start:
{
lean_object* v_res_2971_; 
v_res_2971_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(v_e_2958_, v_a_2959_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_);
lean_dec(v_a_2969_);
lean_dec_ref(v_a_2968_);
lean_dec(v_a_2967_);
lean_dec_ref(v_a_2966_);
lean_dec(v_a_2965_);
lean_dec_ref(v_a_2964_);
lean_dec(v_a_2963_);
lean_dec_ref(v_a_2962_);
lean_dec(v_a_2961_);
lean_dec(v_a_2960_);
lean_dec(v_a_2959_);
return v_res_2971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(lean_object* v_e_2972_, lean_object* v_generation_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_){
_start:
{
lean_object* v___x_2986_; 
v___x_2986_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2972_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_);
return v___x_2986_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___boxed(lean_object* v_e_2987_, lean_object* v_generation_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_){
_start:
{
lean_object* v_res_3001_; 
v_res_3001_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(v_e_2987_, v_generation_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_);
lean_dec(v___y_2999_);
lean_dec_ref(v___y_2998_);
lean_dec(v___y_2997_);
lean_dec_ref(v___y_2996_);
lean_dec(v___y_2995_);
lean_dec_ref(v___y_2994_);
lean_dec(v___y_2993_);
lean_dec_ref(v___y_2992_);
lean_dec(v___y_2991_);
lean_dec(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec(v_generation_2988_);
return v_res_3001_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(lean_object* v_00_u03b2_3002_, lean_object* v_k_3003_, lean_object* v_t_3004_){
_start:
{
uint8_t v___x_3005_; 
v___x_3005_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_3003_, v_t_3004_);
return v___x_3005_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___boxed(lean_object* v_00_u03b2_3006_, lean_object* v_k_3007_, lean_object* v_t_3008_){
_start:
{
uint8_t v_res_3009_; lean_object* v_r_3010_; 
v_res_3009_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(v_00_u03b2_3006_, v_k_3007_, v_t_3008_);
lean_dec(v_t_3008_);
lean_dec(v_k_3007_);
v_r_3010_ = lean_box(v_res_3009_);
return v_r_3010_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2(lean_object* v_00_u03b2_3011_, lean_object* v_k_3012_, lean_object* v_v_3013_, lean_object* v_t_3014_, lean_object* v_hl_3015_){
_start:
{
lean_object* v___x_3016_; 
v___x_3016_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_3012_, v_v_3013_, v_t_3014_);
return v___x_3016_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(lean_object* v_x_3017_, lean_object* v_y_3018_){
_start:
{
uint8_t v___x_3019_; 
v___x_3019_ = lean_nat_dec_lt(v_x_3017_, v_y_3018_);
if (v___x_3019_ == 0)
{
uint8_t v___x_3020_; 
v___x_3020_ = lean_nat_dec_eq(v_x_3017_, v_y_3018_);
if (v___x_3020_ == 0)
{
uint8_t v___x_3021_; 
v___x_3021_ = 2;
return v___x_3021_;
}
else
{
uint8_t v___x_3022_; 
v___x_3022_ = 1;
return v___x_3022_;
}
}
else
{
uint8_t v___x_3023_; 
v___x_3023_ = 0;
return v___x_3023_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed(lean_object* v_x_3024_, lean_object* v_y_3025_){
_start:
{
uint8_t v_res_3026_; lean_object* v_r_3027_; 
v_res_3026_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(v_x_3024_, v_y_3025_);
lean_dec(v_y_3025_);
lean_dec(v_x_3024_);
v_r_3027_ = lean_box(v_res_3026_);
return v_r_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1(lean_object* v___f_3028_, lean_object* v_x1_3029_, lean_object* v_x2_3030_){
_start:
{
lean_object* v___x_3031_; 
v___x_3031_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___f_3028_, v_x1_3029_, v_x2_3030_);
return v___x_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3(lean_object* v___f_3032_, lean_object* v_x1_3033_, lean_object* v_x2_3034_){
_start:
{
lean_object* v___x_3035_; 
v___x_3035_ = l_Std_DTreeMap_Internal_Impl_inter___at___00Std_DTreeMap_inter_spec__0___redArg(v___f_3032_, v_x1_3033_, v_x2_3034_);
return v___x_3035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2(lean_object* v_supported_3038_, lean_object* v_sub_3039_){
_start:
{
lean_object* v___x_3040_; uint8_t v___x_3041_; 
v___x_3040_ = lean_apply_1(v_supported_3038_, v_sub_3039_);
v___x_3041_ = lean_unbox(v___x_3040_);
if (v___x_3041_ == 0)
{
lean_object* v___x_3042_; 
v___x_3042_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0));
return v___x_3042_;
}
else
{
lean_object* v___x_3043_; 
v___x_3043_ = lean_box(0);
return v___x_3043_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(lean_object* v_x_3044_){
_start:
{
lean_object* v___x_3045_; 
v___x_3045_ = lean_box(0);
return v___x_3045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed(lean_object* v_x_3046_){
_start:
{
lean_object* v_res_3047_; 
v_res_3047_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(v_x_3046_);
lean_dec_ref(v_x_3046_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_a_3048_, lean_object* v_x_3049_){
_start:
{
if (!lean_is_scalar(v_x_3049_))
{
lean_object* v_key_3051_; lean_object* v_value_3052_; lean_object* v_tail_3053_; uint8_t v___x_3054_; 
v_key_3051_ = lean_ctor_get(v_x_3049_, 0);
v_value_3052_ = lean_ctor_get(v_x_3049_, 1);
v_tail_3053_ = lean_ctor_get(v_x_3049_, 2);
v___x_3054_ = l_Lean_ExprStructEq_beq(v_key_3051_, v_a_3048_);
if (v___x_3054_ == 0)
{
v_x_3049_ = v_tail_3053_;
goto _start;
}
else
{
lean_object* v___x_3056_; 
lean_inc(v_value_3052_);
v___x_3056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3056_, 0, v_value_3052_);
return v___x_3056_;
}
}
else
{
lean_object* v___x_3050_; 
v___x_3050_ = lean_box(0);
return v___x_3050_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_a_3057_, lean_object* v_x_3058_){
_start:
{
lean_object* v_res_3059_; 
v_res_3059_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3057_, v_x_3058_);
lean_dec(v_x_3058_);
lean_dec_ref(v_a_3057_);
return v_res_3059_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(lean_object* v_m_3060_, lean_object* v_a_3061_){
_start:
{
lean_object* v_buckets_3062_; lean_object* v___x_3063_; uint64_t v___x_3064_; uint64_t v___x_3065_; uint64_t v___x_3066_; uint64_t v_fold_3067_; uint64_t v___x_3068_; uint64_t v___x_3069_; uint64_t v___x_3070_; size_t v___x_3071_; size_t v___x_3072_; size_t v___x_3073_; size_t v___x_3074_; size_t v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; 
v_buckets_3062_ = lean_ctor_get(v_m_3060_, 1);
v___x_3063_ = lean_array_get_size(v_buckets_3062_);
v___x_3064_ = l_Lean_ExprStructEq_hash(v_a_3061_);
v___x_3065_ = 32ULL;
v___x_3066_ = lean_uint64_shift_right(v___x_3064_, v___x_3065_);
v_fold_3067_ = lean_uint64_xor(v___x_3064_, v___x_3066_);
v___x_3068_ = 16ULL;
v___x_3069_ = lean_uint64_shift_right(v_fold_3067_, v___x_3068_);
v___x_3070_ = lean_uint64_xor(v_fold_3067_, v___x_3069_);
v___x_3071_ = lean_uint64_to_usize(v___x_3070_);
v___x_3072_ = lean_usize_of_nat(v___x_3063_);
v___x_3073_ = ((size_t)1ULL);
v___x_3074_ = lean_usize_sub(v___x_3072_, v___x_3073_);
v___x_3075_ = lean_usize_land(v___x_3071_, v___x_3074_);
v___x_3076_ = lean_array_uget_borrowed(v_buckets_3062_, v___x_3075_);
v___x_3077_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3061_, v___x_3076_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_3078_, lean_object* v_a_3079_){
_start:
{
lean_object* v_res_3080_; 
v_res_3080_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3078_, v_a_3079_);
lean_dec_ref(v_a_3079_);
lean_dec_ref(v_m_3078_);
return v_res_3080_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_3081_, lean_object* v_x_3082_){
_start:
{
if (!lean_is_scalar(v_x_3082_))
{
lean_object* v_key_3084_; lean_object* v_tail_3085_; uint8_t v___x_3086_; 
v_key_3084_ = lean_ctor_get(v_x_3082_, 0);
v_tail_3085_ = lean_ctor_get(v_x_3082_, 2);
v___x_3086_ = l_Lean_ExprStructEq_beq(v_key_3084_, v_a_3081_);
if (v___x_3086_ == 0)
{
v_x_3082_ = v_tail_3085_;
goto _start;
}
else
{
return v___x_3086_;
}
}
else
{
uint8_t v___x_3083_; 
v___x_3083_ = 0;
return v___x_3083_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_3088_, lean_object* v_x_3089_){
_start:
{
uint8_t v_res_3090_; lean_object* v_r_3091_; 
v_res_3090_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3088_, v_x_3089_);
lean_dec(v_x_3089_);
lean_dec_ref(v_a_3088_);
v_r_3091_ = lean_box(v_res_3090_);
return v_r_3091_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_3092_, lean_object* v_x_3093_){
_start:
{
if (!lean_is_scalar(v_x_3093_))
{
lean_object* v_key_3094_; lean_object* v_value_3095_; lean_object* v_tail_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3119_; 
v_key_3094_ = lean_ctor_get(v_x_3093_, 0);
v_value_3095_ = lean_ctor_get(v_x_3093_, 1);
v_tail_3096_ = lean_ctor_get(v_x_3093_, 2);
v_isSharedCheck_3119_ = !lean_is_exclusive(v_x_3093_);
if (v_isSharedCheck_3119_ == 0)
{
v___x_3098_ = v_x_3093_;
v_isShared_3099_ = v_isSharedCheck_3119_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_tail_3096_);
lean_inc(v_value_3095_);
lean_inc(v_key_3094_);
lean_dec(v_x_3093_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3119_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v___x_3100_; uint64_t v___x_3101_; uint64_t v___x_3102_; uint64_t v___x_3103_; uint64_t v_fold_3104_; uint64_t v___x_3105_; uint64_t v___x_3106_; uint64_t v___x_3107_; size_t v___x_3108_; size_t v___x_3109_; size_t v___x_3110_; size_t v___x_3111_; size_t v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3115_; 
v___x_3100_ = lean_array_get_size(v_x_3092_);
v___x_3101_ = l_Lean_ExprStructEq_hash(v_key_3094_);
v___x_3102_ = 32ULL;
v___x_3103_ = lean_uint64_shift_right(v___x_3101_, v___x_3102_);
v_fold_3104_ = lean_uint64_xor(v___x_3101_, v___x_3103_);
v___x_3105_ = 16ULL;
v___x_3106_ = lean_uint64_shift_right(v_fold_3104_, v___x_3105_);
v___x_3107_ = lean_uint64_xor(v_fold_3104_, v___x_3106_);
v___x_3108_ = lean_uint64_to_usize(v___x_3107_);
v___x_3109_ = lean_usize_of_nat(v___x_3100_);
v___x_3110_ = ((size_t)1ULL);
v___x_3111_ = lean_usize_sub(v___x_3109_, v___x_3110_);
v___x_3112_ = lean_usize_land(v___x_3108_, v___x_3111_);
v___x_3113_ = lean_array_uget_borrowed(v_x_3092_, v___x_3112_);
lean_inc(v___x_3113_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 2, v___x_3113_);
v___x_3115_ = v___x_3098_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3118_; 
v_reuseFailAlloc_3118_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3118_, 0, v_key_3094_);
lean_ctor_set(v_reuseFailAlloc_3118_, 1, v_value_3095_);
lean_ctor_set(v_reuseFailAlloc_3118_, 2, v___x_3113_);
v___x_3115_ = v_reuseFailAlloc_3118_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
lean_object* v___x_3116_; 
v___x_3116_ = lean_array_uset(v_x_3092_, v___x_3112_, v___x_3115_);
v_x_3092_ = v___x_3116_;
v_x_3093_ = v_tail_3096_;
goto _start;
}
}
}
else
{
return v_x_3092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object* v_i_3120_, lean_object* v_source_3121_, lean_object* v_target_3122_){
_start:
{
lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3123_ = lean_array_get_size(v_source_3121_);
v___x_3124_ = lean_nat_dec_lt(v_i_3120_, v___x_3123_);
if (v___x_3124_ == 0)
{
lean_dec_ref(v_source_3121_);
lean_dec(v_i_3120_);
return v_target_3122_;
}
else
{
lean_object* v_xs_3125_; lean_object* v_es_3126_; lean_object* v___x_3127_; lean_object* v_source_3128_; lean_object* v_target_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v_xs_3125_ = lean_ensure_exclusive_array(v_source_3121_);
v_es_3126_ = lean_array_fget_borrowed(v_xs_3125_, v_i_3120_);
v___x_3127_ = lean_box(0);
v_source_3128_ = lean_array_fset_exclusive_no_dec(v_xs_3125_, v_i_3120_, v___x_3127_);
v_target_3129_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_target_3122_, v_es_3126_);
v___x_3130_ = lean_unsigned_to_nat(1u);
v___x_3131_ = lean_nat_add(v_i_3120_, v___x_3130_);
lean_dec(v_i_3120_);
v_i_3120_ = v___x_3131_;
v_source_3121_ = v_source_3128_;
v_target_3122_ = v_target_3129_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_data_3133_){
_start:
{
lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v_nbuckets_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3134_ = lean_array_get_size(v_data_3133_);
v___x_3135_ = lean_unsigned_to_nat(2u);
v_nbuckets_3136_ = lean_nat_mul(v___x_3134_, v___x_3135_);
v___x_3137_ = lean_unsigned_to_nat(0u);
v___x_3138_ = lean_box(0);
v___x_3139_ = lean_mk_array(v_nbuckets_3136_, v___x_3138_);
v___x_3140_ = lean_array_propagate_mark(v_data_3133_, v___x_3139_);
v___x_3141_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v___x_3137_, v_data_3133_, v___x_3140_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_a_3142_, lean_object* v_b_3143_, lean_object* v_x_3144_){
_start:
{
if (!lean_is_scalar(v_x_3144_))
{
lean_object* v_key_3145_; lean_object* v_value_3146_; lean_object* v_tail_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3159_; 
v_key_3145_ = lean_ctor_get(v_x_3144_, 0);
v_value_3146_ = lean_ctor_get(v_x_3144_, 1);
v_tail_3147_ = lean_ctor_get(v_x_3144_, 2);
v_isSharedCheck_3159_ = !lean_is_exclusive(v_x_3144_);
if (v_isSharedCheck_3159_ == 0)
{
v___x_3149_ = v_x_3144_;
v_isShared_3150_ = v_isSharedCheck_3159_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_tail_3147_);
lean_inc(v_value_3146_);
lean_inc(v_key_3145_);
lean_dec(v_x_3144_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3159_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
uint8_t v___x_3151_; 
v___x_3151_ = l_Lean_ExprStructEq_beq(v_key_3145_, v_a_3142_);
if (v___x_3151_ == 0)
{
lean_object* v___x_3152_; lean_object* v___x_3154_; 
v___x_3152_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3142_, v_b_3143_, v_tail_3147_);
if (v_isShared_3150_ == 0)
{
lean_ctor_set(v___x_3149_, 2, v___x_3152_);
v___x_3154_ = v___x_3149_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v_key_3145_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_value_3146_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v___x_3152_);
v___x_3154_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
return v___x_3154_;
}
}
else
{
lean_object* v___x_3157_; 
lean_dec(v_value_3146_);
lean_dec(v_key_3145_);
if (v_isShared_3150_ == 0)
{
lean_ctor_set(v___x_3149_, 1, v_b_3143_);
lean_ctor_set(v___x_3149_, 0, v_a_3142_);
v___x_3157_ = v___x_3149_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_a_3142_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v_b_3143_);
lean_ctor_set(v_reuseFailAlloc_3158_, 2, v_tail_3147_);
v___x_3157_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
return v___x_3157_;
}
}
}
}
else
{
lean_dec(v_b_3143_);
lean_dec_ref(v_a_3142_);
return v_x_3144_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(lean_object* v_m_3160_, lean_object* v_a_3161_, lean_object* v_b_3162_){
_start:
{
lean_object* v_size_3163_; lean_object* v_buckets_3164_; lean_object* v___x_3166_; uint8_t v_isShared_3167_; uint8_t v_isSharedCheck_3207_; 
v_size_3163_ = lean_ctor_get(v_m_3160_, 0);
v_buckets_3164_ = lean_ctor_get(v_m_3160_, 1);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_m_3160_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3166_ = v_m_3160_;
v_isShared_3167_ = v_isSharedCheck_3207_;
goto v_resetjp_3165_;
}
else
{
lean_inc(v_buckets_3164_);
lean_inc(v_size_3163_);
lean_dec(v_m_3160_);
v___x_3166_ = lean_box(0);
v_isShared_3167_ = v_isSharedCheck_3207_;
goto v_resetjp_3165_;
}
v_resetjp_3165_:
{
lean_object* v___x_3168_; uint64_t v___x_3169_; uint64_t v___x_3170_; uint64_t v___x_3171_; uint64_t v_fold_3172_; uint64_t v___x_3173_; uint64_t v___x_3174_; uint64_t v___x_3175_; size_t v___x_3176_; size_t v___x_3177_; size_t v___x_3178_; size_t v___x_3179_; size_t v___x_3180_; lean_object* v_bkt_3181_; uint8_t v___x_3182_; 
v___x_3168_ = lean_array_get_size(v_buckets_3164_);
v___x_3169_ = l_Lean_ExprStructEq_hash(v_a_3161_);
v___x_3170_ = 32ULL;
v___x_3171_ = lean_uint64_shift_right(v___x_3169_, v___x_3170_);
v_fold_3172_ = lean_uint64_xor(v___x_3169_, v___x_3171_);
v___x_3173_ = 16ULL;
v___x_3174_ = lean_uint64_shift_right(v_fold_3172_, v___x_3173_);
v___x_3175_ = lean_uint64_xor(v_fold_3172_, v___x_3174_);
v___x_3176_ = lean_uint64_to_usize(v___x_3175_);
v___x_3177_ = lean_usize_of_nat(v___x_3168_);
v___x_3178_ = ((size_t)1ULL);
v___x_3179_ = lean_usize_sub(v___x_3177_, v___x_3178_);
v___x_3180_ = lean_usize_land(v___x_3176_, v___x_3179_);
v_bkt_3181_ = lean_array_uget_borrowed(v_buckets_3164_, v___x_3180_);
v___x_3182_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3161_, v_bkt_3181_);
if (v___x_3182_ == 0)
{
lean_object* v___x_3183_; lean_object* v_size_x27_3184_; lean_object* v___x_3185_; lean_object* v_buckets_x27_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; uint8_t v___x_3192_; 
v___x_3183_ = lean_unsigned_to_nat(1u);
v_size_x27_3184_ = lean_nat_add(v_size_3163_, v___x_3183_);
lean_dec(v_size_3163_);
lean_inc(v_bkt_3181_);
v___x_3185_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3185_, 0, v_a_3161_);
lean_ctor_set(v___x_3185_, 1, v_b_3162_);
lean_ctor_set(v___x_3185_, 2, v_bkt_3181_);
v_buckets_x27_3186_ = lean_array_uset(v_buckets_3164_, v___x_3180_, v___x_3185_);
v___x_3187_ = lean_unsigned_to_nat(4u);
v___x_3188_ = lean_nat_mul(v_size_x27_3184_, v___x_3187_);
v___x_3189_ = lean_unsigned_to_nat(3u);
v___x_3190_ = lean_nat_div(v___x_3188_, v___x_3189_);
lean_dec(v___x_3188_);
v___x_3191_ = lean_array_get_size(v_buckets_x27_3186_);
v___x_3192_ = lean_nat_dec_le(v___x_3190_, v___x_3191_);
lean_dec(v___x_3190_);
if (v___x_3192_ == 0)
{
lean_object* v_val_3193_; lean_object* v___x_3195_; 
v_val_3193_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_buckets_x27_3186_);
if (v_isShared_3167_ == 0)
{
lean_ctor_set(v___x_3166_, 1, v_val_3193_);
lean_ctor_set(v___x_3166_, 0, v_size_x27_3184_);
v___x_3195_ = v___x_3166_;
goto v_reusejp_3194_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v_size_x27_3184_);
lean_ctor_set(v_reuseFailAlloc_3196_, 1, v_val_3193_);
v___x_3195_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3194_;
}
v_reusejp_3194_:
{
return v___x_3195_;
}
}
else
{
lean_object* v___x_3198_; 
if (v_isShared_3167_ == 0)
{
lean_ctor_set(v___x_3166_, 1, v_buckets_x27_3186_);
lean_ctor_set(v___x_3166_, 0, v_size_x27_3184_);
v___x_3198_ = v___x_3166_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3199_; 
v_reuseFailAlloc_3199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3199_, 0, v_size_x27_3184_);
lean_ctor_set(v_reuseFailAlloc_3199_, 1, v_buckets_x27_3186_);
v___x_3198_ = v_reuseFailAlloc_3199_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
return v___x_3198_;
}
}
}
else
{
lean_object* v___x_3200_; lean_object* v_buckets_x27_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3205_; 
lean_inc(v_bkt_3181_);
v___x_3200_ = lean_box(0);
v_buckets_x27_3201_ = lean_array_uset(v_buckets_3164_, v___x_3180_, v___x_3200_);
v___x_3202_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3161_, v_b_3162_, v_bkt_3181_);
v___x_3203_ = lean_array_uset(v_buckets_x27_3201_, v___x_3180_, v___x_3202_);
if (v_isShared_3167_ == 0)
{
lean_ctor_set(v___x_3166_, 1, v___x_3203_);
v___x_3205_ = v___x_3166_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_size_3163_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v___x_3203_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
return v___x_3205_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(lean_object* v_atom_3214_, lean_object* v_and_3215_, lean_object* v_or_3216_, lean_object* v_skip_x3f_3217_, lean_object* v_skipConjunct_x3f_3218_, lean_object* v_finishOr_x3f_3219_, lean_object* v_e_3220_, lean_object* v_a_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_){
_start:
{
lean_object* v_a_3235_; lean_object* v___x_3240_; lean_object* v___x_3241_; 
v___x_3240_ = lean_st_ref_get(v_a_3221_);
v___x_3241_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3240_, v_e_3220_);
lean_dec(v___x_3240_);
if (!lean_is_scalar(v___x_3241_))
{
lean_object* v_val_3283_; lean_object* v___x_3285_; uint8_t v_isShared_3286_; uint8_t v_isSharedCheck_3290_; 
lean_dec_ref(v_e_3220_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_dec_ref(v_atom_3214_);
v_val_3283_ = lean_ctor_get(v___x_3241_, 0);
v_isSharedCheck_3290_ = !lean_is_exclusive(v___x_3241_);
if (v_isSharedCheck_3290_ == 0)
{
v___x_3285_ = v___x_3241_;
v_isShared_3286_ = v_isSharedCheck_3290_;
goto v_resetjp_3284_;
}
else
{
lean_inc(v_val_3283_);
lean_dec(v___x_3241_);
v___x_3285_ = lean_box(0);
v_isShared_3286_ = v_isSharedCheck_3290_;
goto v_resetjp_3284_;
}
v_resetjp_3284_:
{
lean_object* v___x_3288_; 
if (v_isShared_3286_ == 0)
{
lean_ctor_set_tag(v___x_3285_, 0);
v___x_3288_ = v___x_3285_;
goto v_reusejp_3287_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v_val_3283_);
v___x_3288_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3287_;
}
v_reusejp_3287_:
{
return v___x_3288_;
}
}
}
else
{
lean_object* v___x_3242_; 
lean_inc_ref(v_skip_x3f_3217_);
lean_inc_ref(v_e_3220_);
v___x_3242_ = lean_apply_1(v_skip_x3f_3217_, v_e_3220_);
if (lean_obj_tag(v___x_3242_) == 1)
{
lean_object* v_val_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3253_; 
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_dec_ref(v_atom_3214_);
v_val_3243_ = lean_ctor_get(v___x_3242_, 0);
v_isSharedCheck_3253_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3253_ == 0)
{
v___x_3245_ = v___x_3242_;
v_isShared_3246_ = v_isSharedCheck_3253_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_val_3243_);
lean_dec(v___x_3242_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3253_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3251_; 
v___x_3247_ = lean_st_ref_take(v_a_3221_);
lean_inc(v_val_3243_);
v___x_3248_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3247_, v_e_3220_, v_val_3243_);
v___x_3249_ = lean_st_ref_put(v_a_3221_, v___x_3248_);
if (v_isShared_3246_ == 0)
{
lean_ctor_set_tag(v___x_3245_, 0);
v___x_3251_ = v___x_3245_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_val_3243_);
v___x_3251_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
return v___x_3251_;
}
}
}
else
{
lean_object* v___x_3254_; uint8_t v___x_3255_; 
lean_dec(v___x_3242_);
v___x_3254_ = l_Lean_Expr_cleanupAnnotations(v_e_3220_);
v___x_3255_ = l_Lean_Expr_isApp(v___x_3254_);
if (v___x_3255_ == 0)
{
lean_object* v___x_3256_; 
lean_dec_ref(v___x_3254_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_inc(v___y_3232_);
lean_inc_ref(v___y_3231_);
lean_inc(v___y_3230_);
lean_inc_ref(v___y_3229_);
lean_inc(v___y_3228_);
lean_inc_ref(v___y_3227_);
lean_inc(v___y_3226_);
lean_inc_ref(v___y_3225_);
lean_inc(v___y_3224_);
lean_inc(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v_e_3220_);
v___x_3256_ = lean_apply_13(v_atom_3214_, v_e_3220_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, lean_box(0));
if (lean_ptr_tag(v___x_3256_) == 0)
{
lean_object* v_a_3257_; 
v_a_3257_ = lean_ctor_get(v___x_3256_, 0);
lean_inc(v_a_3257_);
lean_dec_ref_known(v___x_3256_, 1);
v_a_3235_ = v_a_3257_;
goto v___jp_3234_;
}
else
{
lean_dec_ref(v_e_3220_);
return v___x_3256_;
}
}
else
{
lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3258_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3254_);
v___x_3259_ = l_Lean_Expr_isApp(v___x_3258_);
if (v___x_3259_ == 0)
{
lean_object* v___x_3260_; 
lean_dec_ref(v___x_3258_);
lean_dec_ref(v___x_3254_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_inc(v___y_3232_);
lean_inc_ref(v___y_3231_);
lean_inc(v___y_3230_);
lean_inc_ref(v___y_3229_);
lean_inc(v___y_3228_);
lean_inc_ref(v___y_3227_);
lean_inc(v___y_3226_);
lean_inc_ref(v___y_3225_);
lean_inc(v___y_3224_);
lean_inc(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v_e_3220_);
v___x_3260_ = lean_apply_13(v_atom_3214_, v_e_3220_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, lean_box(0));
if (lean_ptr_tag(v___x_3260_) == 0)
{
lean_object* v_a_3261_; 
v_a_3261_ = lean_ctor_get(v___x_3260_, 0);
lean_inc(v_a_3261_);
lean_dec_ref_known(v___x_3260_, 1);
v_a_3235_ = v_a_3261_;
goto v___jp_3234_;
}
else
{
lean_dec_ref(v_e_3220_);
return v___x_3260_;
}
}
else
{
lean_object* v_arg_3262_; lean_object* v_arg_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; uint8_t v___x_3266_; 
v_arg_3262_ = lean_ctor_get(v___x_3254_, 1);
lean_inc_ref(v_arg_3262_);
lean_dec_ref(v___x_3254_);
v_arg_3263_ = lean_ctor_get(v___x_3258_, 1);
lean_inc_ref(v_arg_3263_);
v___x_3264_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3258_);
lean_dec_ref(v___x_3258_);
v___x_3265_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3266_ = l_Lean_Expr_isConstOf(v___x_3264_, v___x_3265_);
if (v___x_3266_ == 0)
{
lean_object* v___x_3267_; uint8_t v___x_3268_; 
v___x_3267_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3268_ = l_Lean_Expr_isConstOf(v___x_3264_, v___x_3267_);
lean_dec_ref(v___x_3264_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; 
lean_dec_ref(v_arg_3263_);
lean_dec_ref(v_arg_3262_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_inc(v___y_3232_);
lean_inc_ref(v___y_3231_);
lean_inc(v___y_3230_);
lean_inc_ref(v___y_3229_);
lean_inc(v___y_3228_);
lean_inc_ref(v___y_3227_);
lean_inc(v___y_3226_);
lean_inc_ref(v___y_3225_);
lean_inc(v___y_3224_);
lean_inc(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v_e_3220_);
v___x_3269_ = lean_apply_13(v_atom_3214_, v_e_3220_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, lean_box(0));
if (lean_ptr_tag(v___x_3269_) == 0)
{
lean_object* v_a_3270_; 
v_a_3270_ = lean_ctor_get(v___x_3269_, 0);
lean_inc(v_a_3270_);
lean_dec_ref_known(v___x_3269_, 1);
v_a_3235_ = v_a_3270_;
goto v___jp_3234_;
}
else
{
lean_dec_ref(v_e_3220_);
return v___x_3269_;
}
}
else
{
lean_object* v___x_3271_; 
lean_inc_ref(v_finishOr_x3f_3219_);
lean_inc_ref(v_skip_x3f_3217_);
lean_inc(v_or_3216_);
lean_inc(v_and_3215_);
lean_inc_ref(v_atom_3214_);
lean_inc_ref(v_skipConjunct_x3f_3218_);
v___x_3271_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3218_, v_atom_3214_, v_and_3215_, v_or_3216_, v_skip_x3f_3217_, v_finishOr_x3f_3219_, v_arg_3263_, v_a_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_);
if (lean_ptr_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; lean_object* v___x_3273_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3272_);
lean_dec_ref_known(v___x_3271_, 1);
lean_inc(v_and_3215_);
v___x_3273_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3218_, v_atom_3214_, v_and_3215_, v_or_3216_, v_skip_x3f_3217_, v_finishOr_x3f_3219_, v_arg_3262_, v_a_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_);
if (lean_ptr_tag(v___x_3273_) == 0)
{
lean_object* v_a_3274_; lean_object* v___x_3275_; 
v_a_3274_ = lean_ctor_get(v___x_3273_, 0);
lean_inc(v_a_3274_);
lean_dec_ref_known(v___x_3273_, 1);
v___x_3275_ = lean_apply_2(v_and_3215_, v_a_3272_, v_a_3274_);
v_a_3235_ = v___x_3275_;
goto v___jp_3234_;
}
else
{
lean_dec(v_a_3272_);
lean_dec_ref(v_e_3220_);
lean_dec(v_and_3215_);
return v___x_3273_;
}
}
else
{
lean_dec_ref(v_arg_3262_);
lean_dec_ref(v_e_3220_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_dec_ref(v_atom_3214_);
return v___x_3271_;
}
}
}
else
{
lean_object* v___x_3276_; 
lean_dec_ref(v___x_3264_);
lean_inc_ref(v_finishOr_x3f_3219_);
lean_inc_ref(v_skipConjunct_x3f_3218_);
lean_inc_ref(v_skip_x3f_3217_);
lean_inc(v_or_3216_);
lean_inc(v_and_3215_);
lean_inc_ref(v_atom_3214_);
v___x_3276_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3214_, v_and_3215_, v_or_3216_, v_skip_x3f_3217_, v_skipConjunct_x3f_3218_, v_finishOr_x3f_3219_, v_arg_3263_, v_a_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_);
if (lean_ptr_tag(v___x_3276_) == 0)
{
lean_object* v_a_3277_; lean_object* v___x_3278_; 
v_a_3277_ = lean_ctor_get(v___x_3276_, 0);
lean_inc_n(v_a_3277_, 2);
lean_dec_ref_known(v___x_3276_, 1);
lean_inc_ref(v_finishOr_x3f_3219_);
v___x_3278_ = lean_apply_1(v_finishOr_x3f_3219_, v_a_3277_);
if (lean_obj_tag(v___x_3278_) == 1)
{
lean_object* v_val_3279_; 
lean_dec(v_a_3277_);
lean_dec_ref(v_arg_3262_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_dec_ref(v_atom_3214_);
v_val_3279_ = lean_ctor_get(v___x_3278_, 0);
lean_inc(v_val_3279_);
lean_dec_ref_known(v___x_3278_, 1);
v_a_3235_ = v_val_3279_;
goto v___jp_3234_;
}
else
{
lean_object* v___x_3280_; 
lean_dec(v___x_3278_);
lean_inc(v_or_3216_);
v___x_3280_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3214_, v_and_3215_, v_or_3216_, v_skip_x3f_3217_, v_skipConjunct_x3f_3218_, v_finishOr_x3f_3219_, v_arg_3262_, v_a_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_);
if (lean_ptr_tag(v___x_3280_) == 0)
{
lean_object* v_a_3281_; lean_object* v___x_3282_; 
v_a_3281_ = lean_ctor_get(v___x_3280_, 0);
lean_inc(v_a_3281_);
lean_dec_ref_known(v___x_3280_, 1);
v___x_3282_ = lean_apply_2(v_or_3216_, v_a_3277_, v_a_3281_);
v_a_3235_ = v___x_3282_;
goto v___jp_3234_;
}
else
{
lean_dec(v_a_3277_);
lean_dec_ref(v_e_3220_);
lean_dec(v_or_3216_);
return v___x_3280_;
}
}
}
else
{
lean_dec_ref(v_arg_3262_);
lean_dec_ref(v_e_3220_);
lean_dec_ref(v_finishOr_x3f_3219_);
lean_dec_ref(v_skipConjunct_x3f_3218_);
lean_dec_ref(v_skip_x3f_3217_);
lean_dec(v_or_3216_);
lean_dec(v_and_3215_);
lean_dec_ref(v_atom_3214_);
return v___x_3276_;
}
}
}
}
}
}
v___jp_3234_:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; 
v___x_3236_ = lean_st_ref_take(v_a_3221_);
lean_inc(v_a_3235_);
v___x_3237_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3236_, v_e_3220_, v_a_3235_);
v___x_3238_ = lean_st_ref_put(v_a_3221_, v___x_3237_);
v___x_3239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3239_, 0, v_a_3235_);
return v___x_3239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(lean_object* v_skipConjunct_x3f_3291_, lean_object* v_atom_3292_, lean_object* v_and_3293_, lean_object* v_or_3294_, lean_object* v_skip_x3f_3295_, lean_object* v_finishOr_x3f_3296_, lean_object* v_e_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
lean_object* v___x_3311_; 
lean_inc_ref(v_skipConjunct_x3f_3291_);
lean_inc_ref(v_e_3297_);
v___x_3311_ = lean_apply_1(v_skipConjunct_x3f_3291_, v_e_3297_);
if (lean_obj_tag(v___x_3311_) == 1)
{
lean_object* v_val_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3319_; 
lean_dec_ref(v_e_3297_);
lean_dec_ref(v_finishOr_x3f_3296_);
lean_dec_ref(v_skip_x3f_3295_);
lean_dec(v_or_3294_);
lean_dec(v_and_3293_);
lean_dec_ref(v_atom_3292_);
lean_dec_ref(v_skipConjunct_x3f_3291_);
v_val_3312_ = lean_ctor_get(v___x_3311_, 0);
v_isSharedCheck_3319_ = !lean_is_exclusive(v___x_3311_);
if (v_isSharedCheck_3319_ == 0)
{
v___x_3314_ = v___x_3311_;
v_isShared_3315_ = v_isSharedCheck_3319_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_val_3312_);
lean_dec(v___x_3311_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3319_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
lean_object* v___x_3317_; 
if (v_isShared_3315_ == 0)
{
lean_ctor_set_tag(v___x_3314_, 0);
v___x_3317_ = v___x_3314_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3318_; 
v_reuseFailAlloc_3318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3318_, 0, v_val_3312_);
v___x_3317_ = v_reuseFailAlloc_3318_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
return v___x_3317_;
}
}
}
else
{
lean_object* v___x_3320_; 
lean_dec(v___x_3311_);
v___x_3320_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3292_, v_and_3293_, v_or_3294_, v_skip_x3f_3295_, v_skipConjunct_x3f_3291_, v_finishOr_x3f_3296_, v_e_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_, v___y_3308_, v___y_3309_);
return v___x_3320_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_3321_ = _args[0];
lean_object* v_atom_3322_ = _args[1];
lean_object* v_and_3323_ = _args[2];
lean_object* v_or_3324_ = _args[3];
lean_object* v_skip_x3f_3325_ = _args[4];
lean_object* v_finishOr_x3f_3326_ = _args[5];
lean_object* v_e_3327_ = _args[6];
lean_object* v___y_3328_ = _args[7];
lean_object* v___y_3329_ = _args[8];
lean_object* v___y_3330_ = _args[9];
lean_object* v___y_3331_ = _args[10];
lean_object* v___y_3332_ = _args[11];
lean_object* v___y_3333_ = _args[12];
lean_object* v___y_3334_ = _args[13];
lean_object* v___y_3335_ = _args[14];
lean_object* v___y_3336_ = _args[15];
lean_object* v___y_3337_ = _args[16];
lean_object* v___y_3338_ = _args[17];
lean_object* v___y_3339_ = _args[18];
lean_object* v___y_3340_ = _args[19];
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3321_, v_atom_3322_, v_and_3323_, v_or_3324_, v_skip_x3f_3325_, v_finishOr_x3f_3326_, v_e_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_, v___y_3338_, v___y_3339_);
lean_dec(v___y_3339_);
lean_dec_ref(v___y_3338_);
lean_dec(v___y_3337_);
lean_dec_ref(v___y_3336_);
lean_dec(v___y_3335_);
lean_dec_ref(v___y_3334_);
lean_dec(v___y_3333_);
lean_dec_ref(v___y_3332_);
lean_dec(v___y_3331_);
lean_dec(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec(v___y_3328_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3342_ = _args[0];
lean_object* v_and_3343_ = _args[1];
lean_object* v_or_3344_ = _args[2];
lean_object* v_skip_x3f_3345_ = _args[3];
lean_object* v_skipConjunct_x3f_3346_ = _args[4];
lean_object* v_finishOr_x3f_3347_ = _args[5];
lean_object* v_e_3348_ = _args[6];
lean_object* v_a_3349_ = _args[7];
lean_object* v___y_3350_ = _args[8];
lean_object* v___y_3351_ = _args[9];
lean_object* v___y_3352_ = _args[10];
lean_object* v___y_3353_ = _args[11];
lean_object* v___y_3354_ = _args[12];
lean_object* v___y_3355_ = _args[13];
lean_object* v___y_3356_ = _args[14];
lean_object* v___y_3357_ = _args[15];
lean_object* v___y_3358_ = _args[16];
lean_object* v___y_3359_ = _args[17];
lean_object* v___y_3360_ = _args[18];
lean_object* v___y_3361_ = _args[19];
_start:
{
lean_object* v_res_3362_; 
v_res_3362_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3342_, v_and_3343_, v_or_3344_, v_skip_x3f_3345_, v_skipConjunct_x3f_3346_, v_finishOr_x3f_3347_, v_e_3348_, v_a_3349_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_, v___y_3360_);
lean_dec(v___y_3360_);
lean_dec_ref(v___y_3359_);
lean_dec(v___y_3358_);
lean_dec_ref(v___y_3357_);
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec(v___y_3352_);
lean_dec(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec(v_a_3349_);
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(lean_object* v_x_3363_){
_start:
{
lean_object* v___x_3364_; 
v___x_3364_ = lean_box(0);
return v___x_3364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed(lean_object* v_x_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(v_x_3365_);
lean_dec(v_x_3365_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(lean_object* v_atom_3369_, lean_object* v_and_3370_, lean_object* v_or_3371_, lean_object* v_e_3372_, lean_object* v_known_x3f_3373_, lean_object* v_a_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_){
_start:
{
lean_object* v___f_3387_; lean_object* v___f_3388_; lean_object* v___x_3389_; 
v___f_3387_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0));
v___f_3388_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1));
v___x_3389_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3369_, v_and_3370_, v_or_3371_, v_known_x3f_3373_, v___f_3387_, v___f_3388_, v_e_3372_, v_a_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
return v___x_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3390_ = _args[0];
lean_object* v_and_3391_ = _args[1];
lean_object* v_or_3392_ = _args[2];
lean_object* v_e_3393_ = _args[3];
lean_object* v_known_x3f_3394_ = _args[4];
lean_object* v_a_3395_ = _args[5];
lean_object* v___y_3396_ = _args[6];
lean_object* v___y_3397_ = _args[7];
lean_object* v___y_3398_ = _args[8];
lean_object* v___y_3399_ = _args[9];
lean_object* v___y_3400_ = _args[10];
lean_object* v___y_3401_ = _args[11];
lean_object* v___y_3402_ = _args[12];
lean_object* v___y_3403_ = _args[13];
lean_object* v___y_3404_ = _args[14];
lean_object* v___y_3405_ = _args[15];
lean_object* v___y_3406_ = _args[16];
lean_object* v___y_3407_ = _args[17];
_start:
{
lean_object* v_res_3408_; 
v_res_3408_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3390_, v_and_3391_, v_or_3392_, v_e_3393_, v_known_x3f_3394_, v_a_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_);
lean_dec(v___y_3406_);
lean_dec_ref(v___y_3405_);
lean_dec(v___y_3404_);
lean_dec_ref(v___y_3403_);
lean_dec(v___y_3402_);
lean_dec_ref(v___y_3401_);
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec(v_a_3395_);
return v_res_3408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(lean_object* v_e_3415_, lean_object* v_supported_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_, lean_object* v_a_3421_, lean_object* v_a_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_){
_start:
{
lean_object* v___x_3434_; uint8_t v___x_3435_; 
v___x_3434_ = l_Lean_Expr_cleanupAnnotations(v_e_3415_);
v___x_3435_ = l_Lean_Expr_isApp(v___x_3434_);
if (v___x_3435_ == 0)
{
lean_dec_ref(v___x_3434_);
lean_dec_ref(v_supported_3416_);
lean_dec_ref(v_e_3415_);
goto v___jp_3430_;
}
else
{
lean_object* v___x_3436_; uint8_t v___x_3437_; 
v___x_3436_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3434_);
lean_dec_ref(v___x_3434_);
v___x_3437_ = l_Lean_Expr_isApp(v___x_3436_);
if (v___x_3437_ == 0)
{
lean_dec_ref(v___x_3436_);
lean_dec_ref(v_supported_3416_);
lean_dec_ref(v_e_3415_);
goto v___jp_3430_;
}
else
{
lean_object* v___x_3438_; lean_object* v___x_3439_; uint8_t v___x_3440_; 
v___x_3438_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3436_);
lean_dec_ref(v___x_3436_);
v___x_3439_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3440_ = l_Lean_Expr_isConstOf(v___x_3438_, v___x_3439_);
lean_dec_ref(v___x_3438_);
if (v___x_3440_ == 0)
{
lean_dec_ref(v_supported_3416_);
lean_dec_ref(v_e_3415_);
goto v___jp_3430_;
}
else
{
lean_object* v___f_3441_; lean_object* v___f_3442_; lean_object* v___f_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; 
v___f_3441_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1));
v___f_3442_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2));
v___f_3443_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2), 2, 1);
lean_closure_set(v___f_3443_, 0, v_supported_3416_);
v___x_3444_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3));
v___x_3445_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v___x_3444_, v___f_3441_, v___f_3442_, v_e_3415_, v___f_3443_, v_a_3417_, v_a_3418_, v_a_3419_, v_a_3420_, v_a_3421_, v_a_3422_, v_a_3423_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_);
if (lean_ptr_tag(v___x_3445_) == 0)
{
lean_object* v_a_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3459_; 
v_a_3446_ = lean_ctor_get(v___x_3445_, 0);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3445_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3448_ = v___x_3445_;
v_isShared_3449_ = v_isSharedCheck_3459_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_a_3446_);
lean_dec(v___x_3445_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3459_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
if (!lean_is_scalar(v_a_3446_))
{
lean_object* v___x_3450_; lean_object* v___x_3452_; 
lean_dec_ref_known(v_a_3446_, 5);
v___x_3450_ = lean_box(v___x_3440_);
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 0, v___x_3450_);
v___x_3452_ = v___x_3448_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3453_; 
v_reuseFailAlloc_3453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3453_, 0, v___x_3450_);
v___x_3452_ = v_reuseFailAlloc_3453_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
return v___x_3452_;
}
}
else
{
uint8_t v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3457_; 
v___x_3454_ = 0;
v___x_3455_ = lean_box(v___x_3454_);
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 0, v___x_3455_);
v___x_3457_ = v___x_3448_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v___x_3455_);
v___x_3457_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
return v___x_3457_;
}
}
}
}
else
{
lean_object* v_a_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3467_; 
v_a_3460_ = lean_ctor_get(v___x_3445_, 0);
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3445_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3462_ = v___x_3445_;
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_a_3460_);
lean_dec(v___x_3445_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3465_; 
if (v_isShared_3463_ == 0)
{
v___x_3465_ = v___x_3462_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_a_3460_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
}
}
}
v___jp_3430_:
{
uint8_t v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3431_ = 1;
v___x_3432_ = lean_box(v___x_3431_);
v___x_3433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3432_);
return v___x_3433_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed(lean_object* v_e_3468_, lean_object* v_supported_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_, lean_object* v_a_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_, lean_object* v_a_3481_, lean_object* v_a_3482_){
_start:
{
lean_object* v_res_3483_; 
v_res_3483_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(v_e_3468_, v_supported_3469_, v_a_3470_, v_a_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_, v_a_3476_, v_a_3477_, v_a_3478_, v_a_3479_, v_a_3480_, v_a_3481_);
lean_dec(v_a_3481_);
lean_dec_ref(v_a_3480_);
lean_dec(v_a_3479_);
lean_dec_ref(v_a_3478_);
lean_dec(v_a_3477_);
lean_dec_ref(v_a_3476_);
lean_dec(v_a_3475_);
lean_dec_ref(v_a_3474_);
lean_dec(v_a_3473_);
lean_dec(v_a_3472_);
lean_dec(v_a_3471_);
lean_dec(v_a_3470_);
return v_res_3483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(lean_object* v_00_u03c3_3484_, lean_object* v_inst_3485_, lean_object* v_atom_3486_, lean_object* v_and_3487_, lean_object* v_or_3488_, lean_object* v_e_3489_, lean_object* v_known_x3f_3490_, lean_object* v_a_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_){
_start:
{
lean_object* v___x_3504_; 
v___x_3504_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3486_, v_and_3487_, v_or_3488_, v_e_3489_, v_known_x3f_3490_, v_a_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3505_ = _args[0];
lean_object* v_inst_3506_ = _args[1];
lean_object* v_atom_3507_ = _args[2];
lean_object* v_and_3508_ = _args[3];
lean_object* v_or_3509_ = _args[4];
lean_object* v_e_3510_ = _args[5];
lean_object* v_known_x3f_3511_ = _args[6];
lean_object* v_a_3512_ = _args[7];
lean_object* v___y_3513_ = _args[8];
lean_object* v___y_3514_ = _args[9];
lean_object* v___y_3515_ = _args[10];
lean_object* v___y_3516_ = _args[11];
lean_object* v___y_3517_ = _args[12];
lean_object* v___y_3518_ = _args[13];
lean_object* v___y_3519_ = _args[14];
lean_object* v___y_3520_ = _args[15];
lean_object* v___y_3521_ = _args[16];
lean_object* v___y_3522_ = _args[17];
lean_object* v___y_3523_ = _args[18];
lean_object* v___y_3524_ = _args[19];
_start:
{
lean_object* v_res_3525_; 
v_res_3525_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(v_00_u03c3_3505_, v_inst_3506_, v_atom_3507_, v_and_3508_, v_or_3509_, v_e_3510_, v_known_x3f_3511_, v_a_3512_, v___y_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_);
lean_dec(v___y_3523_);
lean_dec_ref(v___y_3522_);
lean_dec(v___y_3521_);
lean_dec_ref(v___y_3520_);
lean_dec(v___y_3519_);
lean_dec_ref(v___y_3518_);
lean_dec(v___y_3517_);
lean_dec_ref(v___y_3516_);
lean_dec(v___y_3515_);
lean_dec(v___y_3514_);
lean_dec(v___y_3513_);
lean_dec(v_a_3512_);
return v_res_3525_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(lean_object* v_00_u03c3_3526_, lean_object* v_inst_3527_, lean_object* v_atom_3528_, lean_object* v_and_3529_, lean_object* v_or_3530_, lean_object* v_skip_x3f_3531_, lean_object* v_skipConjunct_x3f_3532_, lean_object* v_finishOr_x3f_3533_, lean_object* v_e_3534_, lean_object* v_a_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_){
_start:
{
lean_object* v___x_3548_; 
v___x_3548_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3528_, v_and_3529_, v_or_3530_, v_skip_x3f_3531_, v_skipConjunct_x3f_3532_, v_finishOr_x3f_3533_, v_e_3534_, v_a_3535_, v___y_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_);
return v___x_3548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3549_ = _args[0];
lean_object* v_inst_3550_ = _args[1];
lean_object* v_atom_3551_ = _args[2];
lean_object* v_and_3552_ = _args[3];
lean_object* v_or_3553_ = _args[4];
lean_object* v_skip_x3f_3554_ = _args[5];
lean_object* v_skipConjunct_x3f_3555_ = _args[6];
lean_object* v_finishOr_x3f_3556_ = _args[7];
lean_object* v_e_3557_ = _args[8];
lean_object* v_a_3558_ = _args[9];
lean_object* v___y_3559_ = _args[10];
lean_object* v___y_3560_ = _args[11];
lean_object* v___y_3561_ = _args[12];
lean_object* v___y_3562_ = _args[13];
lean_object* v___y_3563_ = _args[14];
lean_object* v___y_3564_ = _args[15];
lean_object* v___y_3565_ = _args[16];
lean_object* v___y_3566_ = _args[17];
lean_object* v___y_3567_ = _args[18];
lean_object* v___y_3568_ = _args[19];
lean_object* v___y_3569_ = _args[20];
lean_object* v___y_3570_ = _args[21];
_start:
{
lean_object* v_res_3571_; 
v_res_3571_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(v_00_u03c3_3549_, v_inst_3550_, v_atom_3551_, v_and_3552_, v_or_3553_, v_skip_x3f_3554_, v_skipConjunct_x3f_3555_, v_finishOr_x3f_3556_, v_e_3557_, v_a_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_, v___y_3564_, v___y_3565_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_);
lean_dec(v___y_3569_);
lean_dec_ref(v___y_3568_);
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3564_);
lean_dec(v___y_3563_);
lean_dec_ref(v___y_3562_);
lean_dec(v___y_3561_);
lean_dec(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec(v_a_3558_);
return v_res_3571_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3572_, lean_object* v_m_3573_, lean_object* v_a_3574_, lean_object* v_b_3575_){
_start:
{
lean_object* v___x_3576_; 
v___x_3576_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v_m_3573_, v_a_3574_, v_b_3575_);
return v___x_3576_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3577_, lean_object* v_m_3578_, lean_object* v_a_3579_){
_start:
{
lean_object* v___x_3580_; 
v___x_3580_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3578_, v_a_3579_);
return v___x_3580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3581_, lean_object* v_m_3582_, lean_object* v_a_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(v_00_u03b2_3581_, v_m_3582_, v_a_3583_);
lean_dec_ref(v_a_3583_);
lean_dec_ref(v_m_3582_);
return v_res_3584_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3585_, lean_object* v_a_3586_, lean_object* v_x_3587_){
_start:
{
uint8_t v___x_3588_; 
v___x_3588_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3586_, v_x_3587_);
return v___x_3588_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3589_, lean_object* v_a_3590_, lean_object* v_x_3591_){
_start:
{
uint8_t v_res_3592_; lean_object* v_r_3593_; 
v_res_3592_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_3589_, v_a_3590_, v_x_3591_);
lean_dec(v_x_3591_);
lean_dec_ref(v_a_3590_);
v_r_3593_ = lean_box(v_res_3592_);
return v_r_3593_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3594_, lean_object* v_data_3595_){
_start:
{
lean_object* v___x_3596_; 
v___x_3596_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_data_3595_);
return v___x_3596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3597_, lean_object* v_a_3598_, lean_object* v_b_3599_, lean_object* v_x_3600_){
_start:
{
lean_object* v___x_3601_; 
v___x_3601_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3598_, v_b_3599_, v_x_3600_);
return v___x_3601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_3602_, lean_object* v_a_3603_, lean_object* v_x_3604_){
_start:
{
lean_object* v___x_3605_; 
v___x_3605_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3603_, v_x_3604_);
return v___x_3605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_00_u03b2_3606_, lean_object* v_a_3607_, lean_object* v_x_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(v_00_u03b2_3606_, v_a_3607_, v_x_3608_);
lean_dec(v_x_3608_);
lean_dec_ref(v_a_3607_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_3610_, lean_object* v_i_3611_, lean_object* v_source_3612_, lean_object* v_target_3613_){
_start:
{
lean_object* v___x_3614_; 
v___x_3614_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_i_3611_, v_source_3612_, v_target_3613_);
return v___x_3614_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_3615_, lean_object* v_x_3616_, lean_object* v_x_3617_){
_start:
{
lean_object* v___x_3618_; 
v___x_3618_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_x_3616_, v_x_3617_);
return v___x_3618_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(uint8_t v_a_3619_, uint8_t v_lia_3620_, lean_object* v_x_3621_){
_start:
{
lean_object* v_ordered_3622_; 
v_ordered_3622_ = lean_ctor_get(v_x_3621_, 0);
if (!lean_is_scalar(v_ordered_3622_))
{
return v_a_3619_;
}
else
{
return v_lia_3620_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed(lean_object* v_a_3623_, lean_object* v_lia_3624_, lean_object* v_x_3625_){
_start:
{
uint8_t v_a_71049__boxed_3626_; uint8_t v_lia_boxed_3627_; uint8_t v_res_3628_; lean_object* v_r_3629_; 
v_a_71049__boxed_3626_ = lean_unbox(v_a_3623_);
v_lia_boxed_3627_ = lean_unbox(v_lia_3624_);
v_res_3628_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(v_a_71049__boxed_3626_, v_lia_boxed_3627_, v_x_3625_);
lean_dec_ref(v_x_3625_);
v_r_3629_ = lean_box(v_res_3628_);
return v_r_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(lean_object* v_a_3630_, lean_object* v_e_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v___x_3645_; 
v___x_3645_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_a_3630_, v_e_3631_, v___y_3634_, v___y_3635_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
return v___x_3645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed(lean_object* v_a_3646_, lean_object* v_e_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_){
_start:
{
lean_object* v_res_3661_; 
v_res_3661_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(v_a_3646_, v_e_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
lean_dec(v___y_3659_);
lean_dec_ref(v___y_3658_);
lean_dec(v___y_3657_);
lean_dec_ref(v___y_3656_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec(v___y_3648_);
return v_res_3661_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(lean_object* v_msg_3662_){
_start:
{
lean_object* v___x_3663_; lean_object* v___x_3664_; 
v___x_3663_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_instInhabitedAdmission;
v___x_3664_ = lean_panic_fn_borrowed(v___x_3663_, v_msg_3662_);
return v___x_3664_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3668_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2));
v___x_3669_ = lean_unsigned_to_nat(11u);
v___x_3670_ = lean_unsigned_to_nat(163u);
v___x_3671_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1));
v___x_3672_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0));
v___x_3673_ = l_mkPanicMessageWithDecl(v___x_3672_, v___x_3671_, v___x_3670_, v___x_3669_, v___x_3668_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(lean_object* v_a_3674_, lean_object* v_x_3675_){
_start:
{
if (!lean_is_scalar(v_x_3675_))
{
lean_object* v_key_3678_; lean_object* v_value_3679_; lean_object* v_tail_3680_; uint8_t v___x_3681_; 
v_key_3678_ = lean_ctor_get(v_x_3675_, 0);
v_value_3679_ = lean_ctor_get(v_x_3675_, 1);
v_tail_3680_ = lean_ctor_get(v_x_3675_, 2);
v___x_3681_ = l_Lean_ExprStructEq_beq(v_key_3678_, v_a_3674_);
if (v___x_3681_ == 0)
{
v_x_3675_ = v_tail_3680_;
goto _start;
}
else
{
lean_inc(v_value_3679_);
return v_value_3679_;
}
}
else
{
lean_object* v___x_3676_; lean_object* v___x_3677_; 
v___x_3676_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3);
v___x_3677_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(v___x_3676_);
return v___x_3677_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___boxed(lean_object* v_a_3683_, lean_object* v_x_3684_){
_start:
{
lean_object* v_res_3685_; 
v_res_3685_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3683_, v_x_3684_);
lean_dec(v_x_3684_);
lean_dec_ref(v_a_3683_);
return v_res_3685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(lean_object* v_m_3686_, lean_object* v_a_3687_){
_start:
{
lean_object* v_buckets_3688_; lean_object* v___x_3689_; uint64_t v___x_3690_; uint64_t v___x_3691_; uint64_t v___x_3692_; uint64_t v_fold_3693_; uint64_t v___x_3694_; uint64_t v___x_3695_; uint64_t v___x_3696_; size_t v___x_3697_; size_t v___x_3698_; size_t v___x_3699_; size_t v___x_3700_; size_t v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; 
v_buckets_3688_ = lean_ctor_get(v_m_3686_, 1);
v___x_3689_ = lean_array_get_size(v_buckets_3688_);
v___x_3690_ = l_Lean_ExprStructEq_hash(v_a_3687_);
v___x_3691_ = 32ULL;
v___x_3692_ = lean_uint64_shift_right(v___x_3690_, v___x_3691_);
v_fold_3693_ = lean_uint64_xor(v___x_3690_, v___x_3692_);
v___x_3694_ = 16ULL;
v___x_3695_ = lean_uint64_shift_right(v_fold_3693_, v___x_3694_);
v___x_3696_ = lean_uint64_xor(v_fold_3693_, v___x_3695_);
v___x_3697_ = lean_uint64_to_usize(v___x_3696_);
v___x_3698_ = lean_usize_of_nat(v___x_3689_);
v___x_3699_ = ((size_t)1ULL);
v___x_3700_ = lean_usize_sub(v___x_3698_, v___x_3699_);
v___x_3701_ = lean_usize_land(v___x_3697_, v___x_3700_);
v___x_3702_ = lean_array_uget_borrowed(v_buckets_3688_, v___x_3701_);
v___x_3703_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3687_, v___x_3702_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1___boxed(lean_object* v_m_3704_, lean_object* v_a_3705_){
_start:
{
lean_object* v_res_3706_; 
v_res_3706_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_m_3704_, v_a_3705_);
lean_dec_ref(v_a_3705_);
lean_dec_ref(v_m_3704_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(lean_object* v_val_3707_, lean_object* v_empty_3708_, lean_object* v_c_3709_){
_start:
{
lean_object* v___x_3710_; uint8_t v_conjunct_3711_; uint8_t v___x_3712_; uint8_t v___x_3713_; 
v___x_3710_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3707_, v_c_3709_);
v_conjunct_3711_ = lean_ctor_get_uint8(v___x_3710_, 1);
lean_dec_ref(v___x_3710_);
v___x_3712_ = 0;
v___x_3713_ = l_Lean_instBEqLBool_beq(v_conjunct_3711_, v___x_3712_);
if (v___x_3713_ == 0)
{
lean_object* v___x_3714_; 
lean_dec(v_empty_3708_);
v___x_3714_ = lean_box(0);
return v___x_3714_;
}
else
{
lean_object* v___x_3715_; 
v___x_3715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3715_, 0, v_empty_3708_);
return v___x_3715_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed(lean_object* v_val_3716_, lean_object* v_empty_3717_, lean_object* v_c_3718_){
_start:
{
lean_object* v_res_3719_; 
v_res_3719_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(v_val_3716_, v_empty_3717_, v_c_3718_);
lean_dec_ref(v_c_3718_);
lean_dec_ref(v_val_3716_);
return v_res_3719_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(lean_object* v_val_3720_, lean_object* v_sub_3721_){
_start:
{
lean_object* v___x_3722_; 
v___x_3722_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_val_3720_, v_sub_3721_);
if (!lean_is_scalar(v___x_3722_))
{
lean_object* v_val_3724_; uint8_t v_supported_3725_; 
v_val_3724_ = lean_ctor_get(v___x_3722_, 0);
lean_inc(v_val_3724_);
lean_dec_ref_known(v___x_3722_, 1);
v_supported_3725_ = lean_ctor_get_uint8(v_val_3724_, 0);
lean_dec(v_val_3724_);
return v_supported_3725_;
}
else
{
uint8_t v___x_3723_; 
v___x_3723_ = 0;
return v___x_3723_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed(lean_object* v_val_3726_, lean_object* v_sub_3727_){
_start:
{
uint8_t v_res_3728_; lean_object* v_r_3729_; 
v_res_3728_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(v_val_3726_, v_sub_3727_);
lean_dec_ref(v_sub_3727_);
lean_dec_ref(v_val_3726_);
v_r_3729_ = lean_box(v_res_3728_);
return v_r_3729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(lean_object* v_canContribute_3730_, lean_object* v_admitConjunct_3731_, lean_object* v_e_3732_, lean_object* v_a_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_){
_start:
{
uint8_t v_supported_3748_; lean_object* v___y_3749_; lean_object* v___x_3756_; lean_object* v_fst_3758_; lean_object* v_snd_3759_; lean_object* v___y_3767_; lean_object* v___x_3770_; 
v___x_3756_ = lean_st_ref_get(v_a_3733_);
v___x_3770_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3756_, v_e_3732_);
lean_dec(v___x_3756_);
if (lean_obj_tag(v___x_3770_) == 1)
{
lean_object* v_val_3771_; lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3778_; 
lean_dec_ref(v_e_3732_);
lean_dec_ref(v_admitConjunct_3731_);
lean_dec_ref(v_canContribute_3730_);
v_val_3771_ = lean_ctor_get(v___x_3770_, 0);
v_isSharedCheck_3778_ = !lean_is_exclusive(v___x_3770_);
if (v_isSharedCheck_3778_ == 0)
{
v___x_3773_ = v___x_3770_;
v_isShared_3774_ = v_isSharedCheck_3778_;
goto v_resetjp_3772_;
}
else
{
lean_inc(v_val_3771_);
lean_dec(v___x_3770_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3778_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v___x_3776_; 
if (v_isShared_3774_ == 0)
{
lean_ctor_set_tag(v___x_3773_, 0);
v___x_3776_ = v___x_3773_;
goto v_reusejp_3775_;
}
else
{
lean_object* v_reuseFailAlloc_3777_; 
v_reuseFailAlloc_3777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3777_, 0, v_val_3771_);
v___x_3776_ = v_reuseFailAlloc_3777_;
goto v_reusejp_3775_;
}
v_reusejp_3775_:
{
return v___x_3776_;
}
}
}
else
{
lean_object* v___x_3779_; uint8_t v___x_3780_; 
lean_dec(v___x_3770_);
v___x_3779_ = l_Lean_Expr_cleanupAnnotations(v_e_3732_);
v___x_3780_ = l_Lean_Expr_isApp(v___x_3779_);
if (v___x_3780_ == 0)
{
lean_dec_ref(v___x_3779_);
lean_dec_ref(v_admitConjunct_3731_);
v___y_3767_ = v_a_3733_;
goto v___jp_3766_;
}
else
{
lean_object* v___x_3781_; uint8_t v___x_3782_; 
v___x_3781_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3779_);
v___x_3782_ = l_Lean_Expr_isApp(v___x_3781_);
if (v___x_3782_ == 0)
{
lean_dec_ref(v___x_3781_);
lean_dec_ref(v___x_3779_);
lean_dec_ref(v_admitConjunct_3731_);
v___y_3767_ = v_a_3733_;
goto v___jp_3766_;
}
else
{
lean_object* v_arg_3783_; lean_object* v_arg_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; uint8_t v___x_3787_; 
v_arg_3783_ = lean_ctor_get(v___x_3779_, 1);
lean_inc_ref(v_arg_3783_);
lean_dec_ref(v___x_3779_);
v_arg_3784_ = lean_ctor_get(v___x_3781_, 1);
lean_inc_ref(v_arg_3784_);
v___x_3785_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3781_);
lean_dec_ref(v___x_3781_);
v___x_3786_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3787_ = l_Lean_Expr_isConstOf(v___x_3785_, v___x_3786_);
if (v___x_3787_ == 0)
{
lean_object* v___x_3788_; uint8_t v___x_3789_; 
v___x_3788_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3789_ = l_Lean_Expr_isConstOf(v___x_3785_, v___x_3788_);
lean_dec_ref(v___x_3785_);
if (v___x_3789_ == 0)
{
lean_dec_ref(v_arg_3784_);
lean_dec_ref(v_arg_3783_);
lean_dec_ref(v_admitConjunct_3731_);
v___y_3767_ = v_a_3733_;
goto v___jp_3766_;
}
else
{
lean_object* v___x_3790_; 
lean_inc_ref(v_admitConjunct_3731_);
lean_inc_ref(v_canContribute_3730_);
v___x_3790_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3730_, v_admitConjunct_3731_, v_arg_3784_, v_a_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_ptr_tag(v___x_3790_) == 0)
{
lean_object* v_a_3791_; lean_object* v___x_3792_; 
v_a_3791_ = lean_ctor_get(v___x_3790_, 0);
lean_inc(v_a_3791_);
lean_dec_ref_known(v___x_3790_, 1);
v___x_3792_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3730_, v_admitConjunct_3731_, v_arg_3783_, v_a_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_ptr_tag(v___x_3792_) == 0)
{
uint8_t v___x_3793_; 
v___x_3793_ = lean_unbox(v_a_3791_);
if (v___x_3793_ == 0)
{
lean_object* v_a_3794_; uint8_t v___x_3795_; 
lean_dec(v_a_3791_);
v_a_3794_ = lean_ctor_get(v___x_3792_, 0);
lean_inc(v_a_3794_);
lean_dec_ref_known(v___x_3792_, 1);
v___x_3795_ = lean_unbox(v_a_3794_);
lean_dec(v_a_3794_);
v_supported_3748_ = v___x_3795_;
v___y_3749_ = v_a_3733_;
goto v___jp_3747_;
}
else
{
uint8_t v___x_3796_; 
lean_dec_ref_known(v___x_3792_, 1);
v___x_3796_ = lean_unbox(v_a_3791_);
lean_dec(v_a_3791_);
v_supported_3748_ = v___x_3796_;
v___y_3749_ = v_a_3733_;
goto v___jp_3747_;
}
}
else
{
lean_object* v_a_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3804_; 
lean_dec(v_a_3791_);
lean_dec_ref(v_e_3732_);
v_a_3797_ = lean_ctor_get(v___x_3792_, 0);
v_isSharedCheck_3804_ = !lean_is_exclusive(v___x_3792_);
if (v_isSharedCheck_3804_ == 0)
{
v___x_3799_ = v___x_3792_;
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_a_3797_);
lean_dec(v___x_3792_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
lean_object* v___x_3802_; 
if (v_isShared_3800_ == 0)
{
v___x_3802_ = v___x_3799_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v_a_3797_);
v___x_3802_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
return v___x_3802_;
}
}
}
}
else
{
lean_object* v_a_3805_; lean_object* v___x_3807_; uint8_t v_isShared_3808_; uint8_t v_isSharedCheck_3812_; 
lean_dec_ref(v_arg_3783_);
lean_dec_ref(v_e_3732_);
lean_dec_ref(v_admitConjunct_3731_);
lean_dec_ref(v_canContribute_3730_);
v_a_3805_ = lean_ctor_get(v___x_3790_, 0);
v_isSharedCheck_3812_ = !lean_is_exclusive(v___x_3790_);
if (v_isSharedCheck_3812_ == 0)
{
v___x_3807_ = v___x_3790_;
v_isShared_3808_ = v_isSharedCheck_3812_;
goto v_resetjp_3806_;
}
else
{
lean_inc(v_a_3805_);
lean_dec(v___x_3790_);
v___x_3807_ = lean_box(0);
v_isShared_3808_ = v_isSharedCheck_3812_;
goto v_resetjp_3806_;
}
v_resetjp_3806_:
{
lean_object* v___x_3810_; 
if (v_isShared_3808_ == 0)
{
v___x_3810_ = v___x_3807_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v_a_3805_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
return v___x_3810_;
}
}
}
}
}
else
{
uint32_t v___x_3813_; uint32_t v___x_3814_; uint8_t v___x_3815_; 
lean_dec_ref(v___x_3785_);
v___x_3813_ = l_Lean_Expr_approxDepth(v_arg_3784_);
v___x_3814_ = l_Lean_Expr_approxDepth(v_arg_3783_);
v___x_3815_ = lean_uint32_dec_le(v___x_3813_, v___x_3814_);
if (v___x_3815_ == 0)
{
v_fst_3758_ = v_arg_3783_;
v_snd_3759_ = v_arg_3784_;
goto v___jp_3757_;
}
else
{
v_fst_3758_ = v_arg_3784_;
v_snd_3759_ = v_arg_3783_;
goto v___jp_3757_;
}
}
}
}
}
v___jp_3747_:
{
uint8_t v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; 
v___x_3750_ = 2;
v___x_3751_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3751_, 0, v_supported_3748_);
lean_ctor_set_uint8(v___x_3751_, 1, v___x_3750_);
v___x_3752_ = lean_st_ref_take(v___y_3749_);
lean_inc_ref(v___x_3751_);
v___x_3753_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3752_, v_e_3732_, v___x_3751_);
v___x_3754_ = lean_st_ref_put(v___y_3749_, v___x_3753_);
v___x_3755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3755_, 0, v___x_3751_);
return v___x_3755_;
}
v___jp_3757_:
{
lean_object* v___x_3760_; 
lean_inc_ref(v_admitConjunct_3731_);
lean_inc_ref(v_canContribute_3730_);
v___x_3760_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3730_, v_admitConjunct_3731_, v_fst_3758_, v_a_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_ptr_tag(v___x_3760_) == 0)
{
lean_object* v_a_3761_; uint8_t v_supported_3762_; 
v_a_3761_ = lean_ctor_get(v___x_3760_, 0);
lean_inc(v_a_3761_);
lean_dec_ref_known(v___x_3760_, 1);
v_supported_3762_ = lean_ctor_get_uint8(v_a_3761_, 0);
lean_dec(v_a_3761_);
if (v_supported_3762_ == 0)
{
lean_dec_ref(v_snd_3759_);
lean_dec_ref(v_admitConjunct_3731_);
lean_dec_ref(v_canContribute_3730_);
v_supported_3748_ = v_supported_3762_;
v___y_3749_ = v_a_3733_;
goto v___jp_3747_;
}
else
{
lean_object* v___x_3763_; 
v___x_3763_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3730_, v_admitConjunct_3731_, v_snd_3759_, v_a_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_);
if (lean_ptr_tag(v___x_3763_) == 0)
{
lean_object* v_a_3764_; uint8_t v_supported_3765_; 
v_a_3764_ = lean_ctor_get(v___x_3763_, 0);
lean_inc(v_a_3764_);
lean_dec_ref_known(v___x_3763_, 1);
v_supported_3765_ = lean_ctor_get_uint8(v_a_3764_, 0);
lean_dec(v_a_3764_);
v_supported_3748_ = v_supported_3765_;
v___y_3749_ = v_a_3733_;
goto v___jp_3747_;
}
else
{
lean_dec_ref(v_e_3732_);
return v___x_3763_;
}
}
}
else
{
lean_dec_ref(v_snd_3759_);
lean_dec_ref(v_e_3732_);
lean_dec_ref(v_admitConjunct_3731_);
lean_dec_ref(v_canContribute_3730_);
return v___x_3760_;
}
}
v___jp_3766_:
{
lean_object* v___x_3768_; uint8_t v___x_3769_; 
lean_inc_ref(v_e_3732_);
v___x_3768_ = lean_apply_1(v_canContribute_3730_, v_e_3732_);
v___x_3769_ = lean_unbox(v___x_3768_);
v_supported_3748_ = v___x_3769_;
v___y_3749_ = v___y_3767_;
goto v___jp_3747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(lean_object* v_canContribute_3816_, lean_object* v_admitConjunct_3817_, lean_object* v_c_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
lean_object* v___x_3833_; 
lean_inc_ref(v_c_3818_);
lean_inc_ref(v_admitConjunct_3817_);
v___x_3833_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3816_, v_admitConjunct_3817_, v_c_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_);
if (lean_ptr_tag(v___x_3833_) == 0)
{
lean_object* v_a_3834_; lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_3876_; 
v_a_3834_ = lean_ctor_get(v___x_3833_, 0);
v_isSharedCheck_3876_ = !lean_is_exclusive(v___x_3833_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3836_ = v___x_3833_;
v_isShared_3837_ = v_isSharedCheck_3876_;
goto v_resetjp_3835_;
}
else
{
lean_inc(v_a_3834_);
lean_dec(v___x_3833_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_3876_;
goto v_resetjp_3835_;
}
v_resetjp_3835_:
{
uint8_t v_supported_3838_; 
v_supported_3838_ = lean_ctor_get_uint8(v_a_3834_, 0);
if (v_supported_3838_ == 0)
{
lean_object* v___x_3839_; lean_object* v___x_3841_; 
lean_dec(v_a_3834_);
lean_dec_ref(v_c_3818_);
lean_dec_ref(v_admitConjunct_3817_);
v___x_3839_ = lean_box(v_supported_3838_);
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 0, v___x_3839_);
v___x_3841_ = v___x_3836_;
goto v_reusejp_3840_;
}
else
{
lean_object* v_reuseFailAlloc_3842_; 
v_reuseFailAlloc_3842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3842_, 0, v___x_3839_);
v___x_3841_ = v_reuseFailAlloc_3842_;
goto v_reusejp_3840_;
}
v_reusejp_3840_:
{
return v___x_3841_;
}
}
else
{
uint8_t v_conjunct_3843_; lean_object* v___x_3845_; uint8_t v_isShared_3846_; uint8_t v_isSharedCheck_3875_; 
v_conjunct_3843_ = lean_ctor_get_uint8(v_a_3834_, 1);
v_isSharedCheck_3875_ = !lean_is_exclusive(v_a_3834_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3845_ = v_a_3834_;
v_isShared_3846_ = v_isSharedCheck_3875_;
goto v_resetjp_3844_;
}
else
{
lean_dec(v_a_3834_);
v___x_3845_ = lean_box(0);
v_isShared_3846_ = v_isSharedCheck_3875_;
goto v_resetjp_3844_;
}
v_resetjp_3844_:
{
switch(v_conjunct_3843_)
{
case 0:
{
uint8_t v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3850_; 
lean_del_object(v___x_3845_);
lean_dec_ref(v_c_3818_);
lean_dec_ref(v_admitConjunct_3817_);
v___x_3847_ = 0;
v___x_3848_ = lean_box(v___x_3847_);
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 0, v___x_3848_);
v___x_3850_ = v___x_3836_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v___x_3848_);
v___x_3850_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
return v___x_3850_;
}
}
case 1:
{
lean_object* v___x_3852_; lean_object* v___x_3854_; 
lean_del_object(v___x_3845_);
lean_dec_ref(v_c_3818_);
lean_dec_ref(v_admitConjunct_3817_);
v___x_3852_ = lean_box(v_supported_3838_);
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 0, v___x_3852_);
v___x_3854_ = v___x_3836_;
goto v_reusejp_3853_;
}
else
{
lean_object* v_reuseFailAlloc_3855_; 
v_reuseFailAlloc_3855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3855_, 0, v___x_3852_);
v___x_3854_ = v_reuseFailAlloc_3855_;
goto v_reusejp_3853_;
}
v_reusejp_3853_:
{
return v___x_3854_;
}
}
case 2:
{
lean_object* v___x_3856_; lean_object* v___f_3857_; lean_object* v___x_3858_; 
lean_del_object(v___x_3836_);
v___x_3856_ = lean_st_ref_get(v___y_3819_);
v___f_3857_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3857_, 0, v___x_3856_);
lean_inc(v___y_3831_);
lean_inc_ref(v___y_3830_);
lean_inc(v___y_3829_);
lean_inc_ref(v___y_3828_);
lean_inc(v___y_3827_);
lean_inc_ref(v___y_3826_);
lean_inc(v___y_3825_);
lean_inc_ref(v___y_3824_);
lean_inc(v___y_3823_);
lean_inc(v___y_3822_);
lean_inc(v___y_3821_);
lean_inc(v___y_3820_);
lean_inc_ref(v_c_3818_);
v___x_3858_ = lean_apply_15(v_admitConjunct_3817_, v_c_3818_, v___f_3857_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_, lean_box(0));
if (lean_ptr_tag(v___x_3858_) == 0)
{
lean_object* v_a_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3874_; 
v_a_3859_ = lean_ctor_get(v___x_3858_, 0);
v_isSharedCheck_3874_ = !lean_is_exclusive(v___x_3858_);
if (v_isSharedCheck_3874_ == 0)
{
v___x_3861_ = v___x_3858_;
v_isShared_3862_ = v_isSharedCheck_3874_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_a_3859_);
lean_dec(v___x_3858_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3874_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v___x_3863_; uint8_t v___x_3864_; uint8_t v___x_3865_; lean_object* v___x_3867_; 
v___x_3863_ = lean_st_ref_take(v___y_3819_);
v___x_3864_ = lean_unbox(v_a_3859_);
v___x_3865_ = l_Lean_Bool_toLBool(v___x_3864_);
if (v_isShared_3846_ == 0)
{
v___x_3867_ = v___x_3845_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3873_; 
v_reuseFailAlloc_3873_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_3873_, 0, v_supported_3838_);
v___x_3867_ = v_reuseFailAlloc_3873_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3871_; 
lean_ctor_set_uint8(v___x_3867_, 1, v___x_3865_);
v___x_3868_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3863_, v_c_3818_, v___x_3867_);
v___x_3869_ = lean_st_ref_put(v___y_3819_, v___x_3868_);
if (v_isShared_3862_ == 0)
{
v___x_3871_ = v___x_3861_;
goto v_reusejp_3870_;
}
else
{
lean_object* v_reuseFailAlloc_3872_; 
v_reuseFailAlloc_3872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3872_, 0, v_a_3859_);
v___x_3871_ = v_reuseFailAlloc_3872_;
goto v_reusejp_3870_;
}
v_reusejp_3870_:
{
return v___x_3871_;
}
}
}
}
else
{
lean_del_object(v___x_3845_);
lean_dec_ref(v_c_3818_);
return v___x_3858_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
else
{
lean_object* v_a_3877_; lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3884_; 
lean_dec_ref(v_c_3818_);
lean_dec_ref(v_admitConjunct_3817_);
v_a_3877_ = lean_ctor_get(v___x_3833_, 0);
v_isSharedCheck_3884_ = !lean_is_exclusive(v___x_3833_);
if (v_isSharedCheck_3884_ == 0)
{
v___x_3879_ = v___x_3833_;
v_isShared_3880_ = v_isSharedCheck_3884_;
goto v_resetjp_3878_;
}
else
{
lean_inc(v_a_3877_);
lean_dec(v___x_3833_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3884_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
lean_object* v___x_3882_; 
if (v_isShared_3880_ == 0)
{
v___x_3882_ = v___x_3879_;
goto v_reusejp_3881_;
}
else
{
lean_object* v_reuseFailAlloc_3883_; 
v_reuseFailAlloc_3883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3883_, 0, v_a_3877_);
v___x_3882_ = v_reuseFailAlloc_3883_;
goto v_reusejp_3881_;
}
v_reusejp_3881_:
{
return v___x_3882_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1___boxed(lean_object** _args){
lean_object* v_canContribute_3885_ = _args[0];
lean_object* v_admitConjunct_3886_ = _args[1];
lean_object* v_c_3887_ = _args[2];
lean_object* v___y_3888_ = _args[3];
lean_object* v___y_3889_ = _args[4];
lean_object* v___y_3890_ = _args[5];
lean_object* v___y_3891_ = _args[6];
lean_object* v___y_3892_ = _args[7];
lean_object* v___y_3893_ = _args[8];
lean_object* v___y_3894_ = _args[9];
lean_object* v___y_3895_ = _args[10];
lean_object* v___y_3896_ = _args[11];
lean_object* v___y_3897_ = _args[12];
lean_object* v___y_3898_ = _args[13];
lean_object* v___y_3899_ = _args[14];
lean_object* v___y_3900_ = _args[15];
lean_object* v___y_3901_ = _args[16];
_start:
{
lean_object* v_res_3902_; 
v_res_3902_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3885_, v_admitConjunct_3886_, v_c_3887_, v___y_3888_, v___y_3889_, v___y_3890_, v___y_3891_, v___y_3892_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_);
lean_dec(v___y_3900_);
lean_dec_ref(v___y_3899_);
lean_dec(v___y_3898_);
lean_dec_ref(v___y_3897_);
lean_dec(v___y_3896_);
lean_dec_ref(v___y_3895_);
lean_dec(v___y_3894_);
lean_dec_ref(v___y_3893_);
lean_dec(v___y_3892_);
lean_dec(v___y_3891_);
lean_dec(v___y_3890_);
lean_dec(v___y_3889_);
lean_dec(v___y_3888_);
return v_res_3902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_canContribute_3903_ = _args[0];
lean_object* v_admitConjunct_3904_ = _args[1];
lean_object* v_e_3905_ = _args[2];
lean_object* v_a_3906_ = _args[3];
lean_object* v___y_3907_ = _args[4];
lean_object* v___y_3908_ = _args[5];
lean_object* v___y_3909_ = _args[6];
lean_object* v___y_3910_ = _args[7];
lean_object* v___y_3911_ = _args[8];
lean_object* v___y_3912_ = _args[9];
lean_object* v___y_3913_ = _args[10];
lean_object* v___y_3914_ = _args[11];
lean_object* v___y_3915_ = _args[12];
lean_object* v___y_3916_ = _args[13];
lean_object* v___y_3917_ = _args[14];
lean_object* v___y_3918_ = _args[15];
lean_object* v___y_3919_ = _args[16];
_start:
{
lean_object* v_res_3920_; 
v_res_3920_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3903_, v_admitConjunct_3904_, v_e_3905_, v_a_3906_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_, v___y_3917_, v___y_3918_);
lean_dec(v___y_3918_);
lean_dec_ref(v___y_3917_);
lean_dec(v___y_3916_);
lean_dec_ref(v___y_3915_);
lean_dec(v___y_3914_);
lean_dec_ref(v___y_3913_);
lean_dec(v___y_3912_);
lean_dec_ref(v___y_3911_);
lean_dec(v___y_3910_);
lean_dec(v___y_3909_);
lean_dec(v___y_3908_);
lean_dec(v___y_3907_);
lean_dec(v_a_3906_);
return v_res_3920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(lean_object* v_val_3921_, lean_object* v_empty_3922_, lean_object* v_c_3923_){
_start:
{
lean_object* v___x_3924_; uint8_t v_supported_3925_; 
v___x_3924_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3921_, v_c_3923_);
v_supported_3925_ = lean_ctor_get_uint8(v___x_3924_, 0);
lean_dec_ref(v___x_3924_);
if (v_supported_3925_ == 0)
{
lean_object* v___x_3926_; 
v___x_3926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3926_, 0, v_empty_3922_);
return v___x_3926_;
}
else
{
lean_object* v___x_3927_; 
lean_dec(v_empty_3922_);
v___x_3927_ = lean_box(0);
return v___x_3927_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed(lean_object* v_val_3928_, lean_object* v_empty_3929_, lean_object* v_c_3930_){
_start:
{
lean_object* v_res_3931_; 
v_res_3931_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(v_val_3928_, v_empty_3929_, v_c_3930_);
lean_dec_ref(v_c_3930_);
lean_dec_ref(v_val_3928_);
return v_res_3931_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(lean_object* v_atom_3932_, lean_object* v_and_3933_, lean_object* v_or_3934_, lean_object* v_skip_x3f_3935_, lean_object* v_skipConjunct_x3f_3936_, lean_object* v_finishOr_x3f_3937_, lean_object* v_e_3938_, lean_object* v_a_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_){
_start:
{
lean_object* v_a_3954_; lean_object* v___x_3959_; lean_object* v___x_3960_; 
v___x_3959_ = lean_st_ref_get(v_a_3939_);
v___x_3960_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3959_, v_e_3938_);
lean_dec(v___x_3959_);
if (!lean_is_scalar(v___x_3960_))
{
lean_object* v_val_4002_; lean_object* v___x_4004_; uint8_t v_isShared_4005_; uint8_t v_isSharedCheck_4009_; 
lean_dec_ref(v_e_3938_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_dec_ref(v_atom_3932_);
v_val_4002_ = lean_ctor_get(v___x_3960_, 0);
v_isSharedCheck_4009_ = !lean_is_exclusive(v___x_3960_);
if (v_isSharedCheck_4009_ == 0)
{
v___x_4004_ = v___x_3960_;
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
else
{
lean_inc(v_val_4002_);
lean_dec(v___x_3960_);
v___x_4004_ = lean_box(0);
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
v_resetjp_4003_:
{
lean_object* v___x_4007_; 
if (v_isShared_4005_ == 0)
{
lean_ctor_set_tag(v___x_4004_, 0);
v___x_4007_ = v___x_4004_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v_val_4002_);
v___x_4007_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
return v___x_4007_;
}
}
}
else
{
lean_object* v___x_3961_; 
lean_inc_ref(v_skip_x3f_3935_);
lean_inc_ref(v_e_3938_);
v___x_3961_ = lean_apply_1(v_skip_x3f_3935_, v_e_3938_);
if (lean_obj_tag(v___x_3961_) == 1)
{
lean_object* v_val_3962_; lean_object* v___x_3964_; uint8_t v_isShared_3965_; uint8_t v_isSharedCheck_3972_; 
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_dec_ref(v_atom_3932_);
v_val_3962_ = lean_ctor_get(v___x_3961_, 0);
v_isSharedCheck_3972_ = !lean_is_exclusive(v___x_3961_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3964_ = v___x_3961_;
v_isShared_3965_ = v_isSharedCheck_3972_;
goto v_resetjp_3963_;
}
else
{
lean_inc(v_val_3962_);
lean_dec(v___x_3961_);
v___x_3964_ = lean_box(0);
v_isShared_3965_ = v_isSharedCheck_3972_;
goto v_resetjp_3963_;
}
v_resetjp_3963_:
{
lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3970_; 
v___x_3966_ = lean_st_ref_take(v_a_3939_);
lean_inc(v_val_3962_);
v___x_3967_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3966_, v_e_3938_, v_val_3962_);
v___x_3968_ = lean_st_ref_put(v_a_3939_, v___x_3967_);
if (v_isShared_3965_ == 0)
{
lean_ctor_set_tag(v___x_3964_, 0);
v___x_3970_ = v___x_3964_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3971_; 
v_reuseFailAlloc_3971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3971_, 0, v_val_3962_);
v___x_3970_ = v_reuseFailAlloc_3971_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
return v___x_3970_;
}
}
}
else
{
lean_object* v___x_3973_; uint8_t v___x_3974_; 
lean_dec(v___x_3961_);
v___x_3973_ = l_Lean_Expr_cleanupAnnotations(v_e_3938_);
v___x_3974_ = l_Lean_Expr_isApp(v___x_3973_);
if (v___x_3974_ == 0)
{
lean_object* v___x_3975_; 
lean_dec_ref(v___x_3973_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_inc(v___y_3951_);
lean_inc_ref(v___y_3950_);
lean_inc(v___y_3949_);
lean_inc_ref(v___y_3948_);
lean_inc(v___y_3947_);
lean_inc_ref(v___y_3946_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc(v___y_3940_);
lean_inc_ref(v_e_3938_);
v___x_3975_ = lean_apply_14(v_atom_3932_, v_e_3938_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_, lean_box(0));
if (lean_ptr_tag(v___x_3975_) == 0)
{
lean_object* v_a_3976_; 
v_a_3976_ = lean_ctor_get(v___x_3975_, 0);
lean_inc(v_a_3976_);
lean_dec_ref_known(v___x_3975_, 1);
v_a_3954_ = v_a_3976_;
goto v___jp_3953_;
}
else
{
lean_dec_ref(v_e_3938_);
return v___x_3975_;
}
}
else
{
lean_object* v___x_3977_; uint8_t v___x_3978_; 
v___x_3977_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3973_);
v___x_3978_ = l_Lean_Expr_isApp(v___x_3977_);
if (v___x_3978_ == 0)
{
lean_object* v___x_3979_; 
lean_dec_ref(v___x_3977_);
lean_dec_ref(v___x_3973_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_inc(v___y_3951_);
lean_inc_ref(v___y_3950_);
lean_inc(v___y_3949_);
lean_inc_ref(v___y_3948_);
lean_inc(v___y_3947_);
lean_inc_ref(v___y_3946_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc(v___y_3940_);
lean_inc_ref(v_e_3938_);
v___x_3979_ = lean_apply_14(v_atom_3932_, v_e_3938_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_, lean_box(0));
if (lean_ptr_tag(v___x_3979_) == 0)
{
lean_object* v_a_3980_; 
v_a_3980_ = lean_ctor_get(v___x_3979_, 0);
lean_inc(v_a_3980_);
lean_dec_ref_known(v___x_3979_, 1);
v_a_3954_ = v_a_3980_;
goto v___jp_3953_;
}
else
{
lean_dec_ref(v_e_3938_);
return v___x_3979_;
}
}
else
{
lean_object* v_arg_3981_; lean_object* v_arg_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; uint8_t v___x_3985_; 
v_arg_3981_ = lean_ctor_get(v___x_3973_, 1);
lean_inc_ref(v_arg_3981_);
lean_dec_ref(v___x_3973_);
v_arg_3982_ = lean_ctor_get(v___x_3977_, 1);
lean_inc_ref(v_arg_3982_);
v___x_3983_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3977_);
lean_dec_ref(v___x_3977_);
v___x_3984_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3985_ = l_Lean_Expr_isConstOf(v___x_3983_, v___x_3984_);
if (v___x_3985_ == 0)
{
lean_object* v___x_3986_; uint8_t v___x_3987_; 
v___x_3986_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3987_ = l_Lean_Expr_isConstOf(v___x_3983_, v___x_3986_);
lean_dec_ref(v___x_3983_);
if (v___x_3987_ == 0)
{
lean_object* v___x_3988_; 
lean_dec_ref(v_arg_3982_);
lean_dec_ref(v_arg_3981_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_inc(v___y_3951_);
lean_inc_ref(v___y_3950_);
lean_inc(v___y_3949_);
lean_inc_ref(v___y_3948_);
lean_inc(v___y_3947_);
lean_inc_ref(v___y_3946_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc(v___y_3940_);
lean_inc_ref(v_e_3938_);
v___x_3988_ = lean_apply_14(v_atom_3932_, v_e_3938_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_, lean_box(0));
if (lean_ptr_tag(v___x_3988_) == 0)
{
lean_object* v_a_3989_; 
v_a_3989_ = lean_ctor_get(v___x_3988_, 0);
lean_inc(v_a_3989_);
lean_dec_ref_known(v___x_3988_, 1);
v_a_3954_ = v_a_3989_;
goto v___jp_3953_;
}
else
{
lean_dec_ref(v_e_3938_);
return v___x_3988_;
}
}
else
{
lean_object* v___x_3990_; 
lean_inc_ref(v_finishOr_x3f_3937_);
lean_inc_ref(v_skip_x3f_3935_);
lean_inc(v_or_3934_);
lean_inc(v_and_3933_);
lean_inc_ref(v_atom_3932_);
lean_inc_ref(v_skipConjunct_x3f_3936_);
v___x_3990_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3936_, v_atom_3932_, v_and_3933_, v_or_3934_, v_skip_x3f_3935_, v_finishOr_x3f_3937_, v_arg_3982_, v_a_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_);
if (lean_ptr_tag(v___x_3990_) == 0)
{
lean_object* v_a_3991_; lean_object* v___x_3992_; 
v_a_3991_ = lean_ctor_get(v___x_3990_, 0);
lean_inc(v_a_3991_);
lean_dec_ref_known(v___x_3990_, 1);
lean_inc(v_and_3933_);
v___x_3992_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3936_, v_atom_3932_, v_and_3933_, v_or_3934_, v_skip_x3f_3935_, v_finishOr_x3f_3937_, v_arg_3981_, v_a_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_);
if (lean_ptr_tag(v___x_3992_) == 0)
{
lean_object* v_a_3993_; lean_object* v___x_3994_; 
v_a_3993_ = lean_ctor_get(v___x_3992_, 0);
lean_inc(v_a_3993_);
lean_dec_ref_known(v___x_3992_, 1);
v___x_3994_ = lean_apply_2(v_and_3933_, v_a_3991_, v_a_3993_);
v_a_3954_ = v___x_3994_;
goto v___jp_3953_;
}
else
{
lean_dec(v_a_3991_);
lean_dec_ref(v_e_3938_);
lean_dec(v_and_3933_);
return v___x_3992_;
}
}
else
{
lean_dec_ref(v_arg_3981_);
lean_dec_ref(v_e_3938_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_dec_ref(v_atom_3932_);
return v___x_3990_;
}
}
}
else
{
lean_object* v___x_3995_; 
lean_dec_ref(v___x_3983_);
lean_inc_ref(v_finishOr_x3f_3937_);
lean_inc_ref(v_skipConjunct_x3f_3936_);
lean_inc_ref(v_skip_x3f_3935_);
lean_inc(v_or_3934_);
lean_inc(v_and_3933_);
lean_inc_ref(v_atom_3932_);
v___x_3995_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3932_, v_and_3933_, v_or_3934_, v_skip_x3f_3935_, v_skipConjunct_x3f_3936_, v_finishOr_x3f_3937_, v_arg_3982_, v_a_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_);
if (lean_ptr_tag(v___x_3995_) == 0)
{
lean_object* v_a_3996_; lean_object* v___x_3997_; 
v_a_3996_ = lean_ctor_get(v___x_3995_, 0);
lean_inc_n(v_a_3996_, 2);
lean_dec_ref_known(v___x_3995_, 1);
lean_inc_ref(v_finishOr_x3f_3937_);
v___x_3997_ = lean_apply_1(v_finishOr_x3f_3937_, v_a_3996_);
if (lean_obj_tag(v___x_3997_) == 1)
{
lean_object* v_val_3998_; 
lean_dec(v_a_3996_);
lean_dec_ref(v_arg_3981_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_dec_ref(v_atom_3932_);
v_val_3998_ = lean_ctor_get(v___x_3997_, 0);
lean_inc(v_val_3998_);
lean_dec_ref_known(v___x_3997_, 1);
v_a_3954_ = v_val_3998_;
goto v___jp_3953_;
}
else
{
lean_object* v___x_3999_; 
lean_dec(v___x_3997_);
lean_inc(v_or_3934_);
v___x_3999_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3932_, v_and_3933_, v_or_3934_, v_skip_x3f_3935_, v_skipConjunct_x3f_3936_, v_finishOr_x3f_3937_, v_arg_3981_, v_a_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_, v___y_3951_);
if (lean_ptr_tag(v___x_3999_) == 0)
{
lean_object* v_a_4000_; lean_object* v___x_4001_; 
v_a_4000_ = lean_ctor_get(v___x_3999_, 0);
lean_inc(v_a_4000_);
lean_dec_ref_known(v___x_3999_, 1);
v___x_4001_ = lean_apply_2(v_or_3934_, v_a_3996_, v_a_4000_);
v_a_3954_ = v___x_4001_;
goto v___jp_3953_;
}
else
{
lean_dec(v_a_3996_);
lean_dec_ref(v_e_3938_);
lean_dec(v_or_3934_);
return v___x_3999_;
}
}
}
else
{
lean_dec_ref(v_arg_3981_);
lean_dec_ref(v_e_3938_);
lean_dec_ref(v_finishOr_x3f_3937_);
lean_dec_ref(v_skipConjunct_x3f_3936_);
lean_dec_ref(v_skip_x3f_3935_);
lean_dec(v_or_3934_);
lean_dec(v_and_3933_);
lean_dec_ref(v_atom_3932_);
return v___x_3995_;
}
}
}
}
}
}
v___jp_3953_:
{
lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v___x_3955_ = lean_st_ref_take(v_a_3939_);
lean_inc(v_a_3954_);
v___x_3956_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3955_, v_e_3938_, v_a_3954_);
v___x_3957_ = lean_st_ref_put(v_a_3939_, v___x_3956_);
v___x_3958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3958_, 0, v_a_3954_);
return v___x_3958_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(lean_object* v_skipConjunct_x3f_4010_, lean_object* v_atom_4011_, lean_object* v_and_4012_, lean_object* v_or_4013_, lean_object* v_skip_x3f_4014_, lean_object* v_finishOr_x3f_4015_, lean_object* v_e_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_){
_start:
{
lean_object* v___x_4031_; 
lean_inc_ref(v_skipConjunct_x3f_4010_);
lean_inc_ref(v_e_4016_);
v___x_4031_ = lean_apply_1(v_skipConjunct_x3f_4010_, v_e_4016_);
if (lean_obj_tag(v___x_4031_) == 1)
{
lean_object* v_val_4032_; lean_object* v___x_4034_; uint8_t v_isShared_4035_; uint8_t v_isSharedCheck_4039_; 
lean_dec_ref(v_e_4016_);
lean_dec_ref(v_finishOr_x3f_4015_);
lean_dec_ref(v_skip_x3f_4014_);
lean_dec(v_or_4013_);
lean_dec(v_and_4012_);
lean_dec_ref(v_atom_4011_);
lean_dec_ref(v_skipConjunct_x3f_4010_);
v_val_4032_ = lean_ctor_get(v___x_4031_, 0);
v_isSharedCheck_4039_ = !lean_is_exclusive(v___x_4031_);
if (v_isSharedCheck_4039_ == 0)
{
v___x_4034_ = v___x_4031_;
v_isShared_4035_ = v_isSharedCheck_4039_;
goto v_resetjp_4033_;
}
else
{
lean_inc(v_val_4032_);
lean_dec(v___x_4031_);
v___x_4034_ = lean_box(0);
v_isShared_4035_ = v_isSharedCheck_4039_;
goto v_resetjp_4033_;
}
v_resetjp_4033_:
{
lean_object* v___x_4037_; 
if (v_isShared_4035_ == 0)
{
lean_ctor_set_tag(v___x_4034_, 0);
v___x_4037_ = v___x_4034_;
goto v_reusejp_4036_;
}
else
{
lean_object* v_reuseFailAlloc_4038_; 
v_reuseFailAlloc_4038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4038_, 0, v_val_4032_);
v___x_4037_ = v_reuseFailAlloc_4038_;
goto v_reusejp_4036_;
}
v_reusejp_4036_:
{
return v___x_4037_;
}
}
}
else
{
lean_object* v___x_4040_; 
lean_dec(v___x_4031_);
v___x_4040_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4011_, v_and_4012_, v_or_4013_, v_skip_x3f_4014_, v_skipConjunct_x3f_4010_, v_finishOr_x3f_4015_, v_e_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
return v___x_4040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_4041_ = _args[0];
lean_object* v_atom_4042_ = _args[1];
lean_object* v_and_4043_ = _args[2];
lean_object* v_or_4044_ = _args[3];
lean_object* v_skip_x3f_4045_ = _args[4];
lean_object* v_finishOr_x3f_4046_ = _args[5];
lean_object* v_e_4047_ = _args[6];
lean_object* v___y_4048_ = _args[7];
lean_object* v___y_4049_ = _args[8];
lean_object* v___y_4050_ = _args[9];
lean_object* v___y_4051_ = _args[10];
lean_object* v___y_4052_ = _args[11];
lean_object* v___y_4053_ = _args[12];
lean_object* v___y_4054_ = _args[13];
lean_object* v___y_4055_ = _args[14];
lean_object* v___y_4056_ = _args[15];
lean_object* v___y_4057_ = _args[16];
lean_object* v___y_4058_ = _args[17];
lean_object* v___y_4059_ = _args[18];
lean_object* v___y_4060_ = _args[19];
lean_object* v___y_4061_ = _args[20];
_start:
{
lean_object* v_res_4062_; 
v_res_4062_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_4041_, v_atom_4042_, v_and_4043_, v_or_4044_, v_skip_x3f_4045_, v_finishOr_x3f_4046_, v_e_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_);
lean_dec(v___y_4060_);
lean_dec_ref(v___y_4059_);
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
lean_dec(v___y_4056_);
lean_dec_ref(v___y_4055_);
lean_dec(v___y_4054_);
lean_dec_ref(v___y_4053_);
lean_dec(v___y_4052_);
lean_dec(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec(v___y_4049_);
lean_dec(v___y_4048_);
return v_res_4062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_atom_4063_ = _args[0];
lean_object* v_and_4064_ = _args[1];
lean_object* v_or_4065_ = _args[2];
lean_object* v_skip_x3f_4066_ = _args[3];
lean_object* v_skipConjunct_x3f_4067_ = _args[4];
lean_object* v_finishOr_x3f_4068_ = _args[5];
lean_object* v_e_4069_ = _args[6];
lean_object* v_a_4070_ = _args[7];
lean_object* v___y_4071_ = _args[8];
lean_object* v___y_4072_ = _args[9];
lean_object* v___y_4073_ = _args[10];
lean_object* v___y_4074_ = _args[11];
lean_object* v___y_4075_ = _args[12];
lean_object* v___y_4076_ = _args[13];
lean_object* v___y_4077_ = _args[14];
lean_object* v___y_4078_ = _args[15];
lean_object* v___y_4079_ = _args[16];
lean_object* v___y_4080_ = _args[17];
lean_object* v___y_4081_ = _args[18];
lean_object* v___y_4082_ = _args[19];
lean_object* v___y_4083_ = _args[20];
_start:
{
lean_object* v_res_4084_; 
v_res_4084_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4063_, v_and_4064_, v_or_4065_, v_skip_x3f_4066_, v_skipConjunct_x3f_4067_, v_finishOr_x3f_4068_, v_e_4069_, v_a_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_);
lean_dec(v___y_4082_);
lean_dec_ref(v___y_4081_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
lean_dec(v___y_4078_);
lean_dec_ref(v___y_4077_);
lean_dec(v___y_4076_);
lean_dec_ref(v___y_4075_);
lean_dec(v___y_4074_);
lean_dec(v___y_4073_);
lean_dec(v___y_4072_);
lean_dec(v___y_4071_);
lean_dec(v_a_4070_);
return v_res_4084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(lean_object* v_00_u03c3_4085_, lean_object* v_inst_4086_, lean_object* v_atom_4087_, lean_object* v_and_4088_, lean_object* v_or_4089_, lean_object* v_skip_x3f_4090_, lean_object* v_skipConjunct_x3f_4091_, lean_object* v_finishOr_x3f_4092_, lean_object* v_e_4093_, lean_object* v_a_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
lean_object* v___x_4108_; 
v___x_4108_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4087_, v_and_4088_, v_or_4089_, v_skip_x3f_4090_, v_skipConjunct_x3f_4091_, v_finishOr_x3f_4092_, v_e_4093_, v_a_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_, v___y_4103_, v___y_4104_, v___y_4105_, v___y_4106_);
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03c3_4109_ = _args[0];
lean_object* v_inst_4110_ = _args[1];
lean_object* v_atom_4111_ = _args[2];
lean_object* v_and_4112_ = _args[3];
lean_object* v_or_4113_ = _args[4];
lean_object* v_skip_x3f_4114_ = _args[5];
lean_object* v_skipConjunct_x3f_4115_ = _args[6];
lean_object* v_finishOr_x3f_4116_ = _args[7];
lean_object* v_e_4117_ = _args[8];
lean_object* v_a_4118_ = _args[9];
lean_object* v___y_4119_ = _args[10];
lean_object* v___y_4120_ = _args[11];
lean_object* v___y_4121_ = _args[12];
lean_object* v___y_4122_ = _args[13];
lean_object* v___y_4123_ = _args[14];
lean_object* v___y_4124_ = _args[15];
lean_object* v___y_4125_ = _args[16];
lean_object* v___y_4126_ = _args[17];
lean_object* v___y_4127_ = _args[18];
lean_object* v___y_4128_ = _args[19];
lean_object* v___y_4129_ = _args[20];
lean_object* v___y_4130_ = _args[21];
lean_object* v___y_4131_ = _args[22];
_start:
{
lean_object* v_res_4132_; 
v_res_4132_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(v_00_u03c3_4109_, v_inst_4110_, v_atom_4111_, v_and_4112_, v_or_4113_, v_skip_x3f_4114_, v_skipConjunct_x3f_4115_, v_finishOr_x3f_4116_, v_e_4117_, v_a_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_);
lean_dec(v___y_4130_);
lean_dec_ref(v___y_4129_);
lean_dec(v___y_4128_);
lean_dec_ref(v___y_4127_);
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4125_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___y_4122_);
lean_dec(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec(v___y_4119_);
lean_dec(v_a_4118_);
return v_res_4132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0(lean_object* v_isEmpty_4133_, lean_object* v_empty_4134_, lean_object* v_x_4135_){
_start:
{
lean_object* v___x_4136_; uint8_t v___x_4137_; 
v___x_4136_ = lean_apply_1(v_isEmpty_4133_, v_x_4135_);
v___x_4137_ = lean_unbox(v___x_4136_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4138_; 
lean_dec(v_empty_4134_);
v___x_4138_ = lean_box(0);
return v___x_4138_;
}
else
{
lean_object* v___x_4139_; 
v___x_4139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4139_, 0, v_empty_4134_);
return v___x_4139_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
v___x_4140_ = lean_box(0);
v___x_4141_ = lean_unsigned_to_nat(16u);
v___x_4142_ = lean_mk_array(v___x_4141_, v___x_4140_);
return v___x_4142_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; 
v___x_4143_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0);
v___x_4144_ = lean_unsigned_to_nat(0u);
v___x_4145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4145_, 0, v___x_4144_);
lean_ctor_set(v___x_4145_, 1, v___x_4143_);
return v___x_4145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(lean_object* v_x_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_){
_start:
{
lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; 
v___x_4160_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4161_ = lean_st_mk_ref(v___x_4160_);
lean_inc(v___y_4158_);
lean_inc_ref(v___y_4157_);
lean_inc(v___y_4156_);
lean_inc_ref(v___y_4155_);
lean_inc(v___y_4154_);
lean_inc_ref(v___y_4153_);
lean_inc(v___y_4152_);
lean_inc_ref(v___y_4151_);
lean_inc(v___y_4150_);
lean_inc(v___y_4149_);
lean_inc(v___y_4148_);
lean_inc(v___y_4147_);
lean_inc(v___x_4161_);
v___x_4162_ = lean_apply_14(v_x_4146_, v___x_4161_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_, v___y_4158_, lean_box(0));
if (lean_ptr_tag(v___x_4162_) == 0)
{
lean_object* v_a_4163_; lean_object* v___x_4165_; uint8_t v_isShared_4166_; uint8_t v_isSharedCheck_4172_; 
v_a_4163_ = lean_ctor_get(v___x_4162_, 0);
v_isSharedCheck_4172_ = !lean_is_exclusive(v___x_4162_);
if (v_isSharedCheck_4172_ == 0)
{
v___x_4165_ = v___x_4162_;
v_isShared_4166_ = v_isSharedCheck_4172_;
goto v_resetjp_4164_;
}
else
{
lean_inc(v_a_4163_);
lean_dec(v___x_4162_);
v___x_4165_ = lean_box(0);
v_isShared_4166_ = v_isSharedCheck_4172_;
goto v_resetjp_4164_;
}
v_resetjp_4164_:
{
lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4170_; 
v___x_4167_ = lean_st_ref_get(v___x_4161_);
lean_dec(v___x_4161_);
v___x_4168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4168_, 0, v_a_4163_);
lean_ctor_set(v___x_4168_, 1, v___x_4167_);
if (v_isShared_4166_ == 0)
{
lean_ctor_set(v___x_4165_, 0, v___x_4168_);
v___x_4170_ = v___x_4165_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4171_; 
v_reuseFailAlloc_4171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4171_, 0, v___x_4168_);
v___x_4170_ = v_reuseFailAlloc_4171_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
return v___x_4170_;
}
}
}
else
{
lean_object* v_a_4173_; lean_object* v___x_4175_; uint8_t v_isShared_4176_; uint8_t v_isSharedCheck_4180_; 
lean_dec(v___x_4161_);
v_a_4173_ = lean_ctor_get(v___x_4162_, 0);
v_isSharedCheck_4180_ = !lean_is_exclusive(v___x_4162_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4175_ = v___x_4162_;
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
else
{
lean_inc(v_a_4173_);
lean_dec(v___x_4162_);
v___x_4175_ = lean_box(0);
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
v_resetjp_4174_:
{
lean_object* v___x_4178_; 
if (v_isShared_4176_ == 0)
{
v___x_4178_ = v___x_4175_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4179_; 
v_reuseFailAlloc_4179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4179_, 0, v_a_4173_);
v___x_4178_ = v_reuseFailAlloc_4179_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
return v___x_4178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___boxed(lean_object* v_x_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
lean_object* v_res_4195_; 
v_res_4195_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_);
lean_dec(v___y_4193_);
lean_dec_ref(v___y_4192_);
lean_dec(v___y_4191_);
lean_dec_ref(v___y_4190_);
lean_dec(v___y_4189_);
lean_dec_ref(v___y_4188_);
lean_dec(v___y_4187_);
lean_dec_ref(v___y_4186_);
lean_dec(v___y_4185_);
lean_dec(v___y_4184_);
lean_dec(v___y_4183_);
lean_dec(v___y_4182_);
return v_res_4195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(lean_object* v_canContribute_4196_, lean_object* v_empty_4197_, lean_object* v_isEmpty_4198_, lean_object* v_atom_4199_, lean_object* v_and_4200_, lean_object* v_or_4201_, lean_object* v_e_4202_, lean_object* v_admitConjunct_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_){
_start:
{
lean_object* v_finishOr_x3f_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___x_4220_; 
lean_inc(v_empty_4197_);
v_finishOr_x3f_4217_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v_finishOr_x3f_4217_, 0, v_isEmpty_4198_);
lean_closure_set(v_finishOr_x3f_4217_, 1, v_empty_4197_);
v___x_4218_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4219_ = lean_st_mk_ref(v___x_4218_);
lean_inc_ref(v_e_4202_);
v___x_4220_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_4196_, v_admitConjunct_4203_, v_e_4202_, v___x_4219_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_);
if (lean_ptr_tag(v___x_4220_) == 0)
{
lean_object* v_a_4221_; lean_object* v___x_4223_; uint8_t v_isShared_4224_; uint8_t v_isSharedCheck_4236_; 
v_a_4221_ = lean_ctor_get(v___x_4220_, 0);
v_isSharedCheck_4236_ = !lean_is_exclusive(v___x_4220_);
if (v_isSharedCheck_4236_ == 0)
{
v___x_4223_ = v___x_4220_;
v_isShared_4224_ = v_isSharedCheck_4236_;
goto v_resetjp_4222_;
}
else
{
lean_inc(v_a_4221_);
lean_dec(v___x_4220_);
v___x_4223_ = lean_box(0);
v_isShared_4224_ = v_isSharedCheck_4236_;
goto v_resetjp_4222_;
}
v_resetjp_4222_:
{
lean_object* v___x_4225_; uint8_t v_supported_4226_; 
v___x_4225_ = lean_st_ref_get(v___x_4219_);
lean_dec(v___x_4219_);
v_supported_4226_ = lean_ctor_get_uint8(v_a_4221_, 0);
lean_dec(v_a_4221_);
if (v_supported_4226_ == 0)
{
lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4230_; 
lean_dec(v___x_4225_);
lean_dec_ref(v_finishOr_x3f_4217_);
lean_dec(v_or_4201_);
lean_dec(v_and_4200_);
lean_dec_ref(v_atom_4199_);
lean_inc(v_empty_4197_);
v___x_4227_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_4218_, v_e_4202_, v_empty_4197_);
v___x_4228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4228_, 0, v_empty_4197_);
lean_ctor_set(v___x_4228_, 1, v___x_4227_);
if (v_isShared_4224_ == 0)
{
lean_ctor_set(v___x_4223_, 0, v___x_4228_);
v___x_4230_ = v___x_4223_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4231_; 
v_reuseFailAlloc_4231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4231_, 0, v___x_4228_);
v___x_4230_ = v_reuseFailAlloc_4231_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
return v___x_4230_;
}
}
else
{
lean_object* v_skip_x3f_4232_; lean_object* v_skipConjunct_x3f_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; 
lean_del_object(v___x_4223_);
lean_inc(v_empty_4197_);
lean_inc(v___x_4225_);
v_skip_x3f_4232_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v_skip_x3f_4232_, 0, v___x_4225_);
lean_closure_set(v_skip_x3f_4232_, 1, v_empty_4197_);
v_skipConjunct_x3f_4233_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v_skipConjunct_x3f_4233_, 0, v___x_4225_);
lean_closure_set(v_skipConjunct_x3f_4233_, 1, v_empty_4197_);
v___x_4234_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed), 23, 9);
lean_closure_set(v___x_4234_, 0, lean_box(0));
lean_closure_set(v___x_4234_, 1, lean_box(0));
lean_closure_set(v___x_4234_, 2, v_atom_4199_);
lean_closure_set(v___x_4234_, 3, v_and_4200_);
lean_closure_set(v___x_4234_, 4, v_or_4201_);
lean_closure_set(v___x_4234_, 5, v_skip_x3f_4232_);
lean_closure_set(v___x_4234_, 6, v_skipConjunct_x3f_4233_);
lean_closure_set(v___x_4234_, 7, v_finishOr_x3f_4217_);
lean_closure_set(v___x_4234_, 8, v_e_4202_);
v___x_4235_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v___x_4234_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_);
return v___x_4235_;
}
}
}
else
{
lean_object* v_a_4237_; lean_object* v___x_4239_; uint8_t v_isShared_4240_; uint8_t v_isSharedCheck_4244_; 
lean_dec(v___x_4219_);
lean_dec_ref(v_finishOr_x3f_4217_);
lean_dec_ref(v_e_4202_);
lean_dec(v_or_4201_);
lean_dec(v_and_4200_);
lean_dec_ref(v_atom_4199_);
lean_dec(v_empty_4197_);
v_a_4237_ = lean_ctor_get(v___x_4220_, 0);
v_isSharedCheck_4244_ = !lean_is_exclusive(v___x_4220_);
if (v_isSharedCheck_4244_ == 0)
{
v___x_4239_ = v___x_4220_;
v_isShared_4240_ = v_isSharedCheck_4244_;
goto v_resetjp_4238_;
}
else
{
lean_inc(v_a_4237_);
lean_dec(v___x_4220_);
v___x_4239_ = lean_box(0);
v_isShared_4240_ = v_isSharedCheck_4244_;
goto v_resetjp_4238_;
}
v_resetjp_4238_:
{
lean_object* v___x_4242_; 
if (v_isShared_4240_ == 0)
{
v___x_4242_ = v___x_4239_;
goto v_reusejp_4241_;
}
else
{
lean_object* v_reuseFailAlloc_4243_; 
v_reuseFailAlloc_4243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4243_, 0, v_a_4237_);
v___x_4242_ = v_reuseFailAlloc_4243_;
goto v_reusejp_4241_;
}
v_reusejp_4241_:
{
return v___x_4242_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_canContribute_4245_ = _args[0];
lean_object* v_empty_4246_ = _args[1];
lean_object* v_isEmpty_4247_ = _args[2];
lean_object* v_atom_4248_ = _args[3];
lean_object* v_and_4249_ = _args[4];
lean_object* v_or_4250_ = _args[5];
lean_object* v_e_4251_ = _args[6];
lean_object* v_admitConjunct_4252_ = _args[7];
lean_object* v___y_4253_ = _args[8];
lean_object* v___y_4254_ = _args[9];
lean_object* v___y_4255_ = _args[10];
lean_object* v___y_4256_ = _args[11];
lean_object* v___y_4257_ = _args[12];
lean_object* v___y_4258_ = _args[13];
lean_object* v___y_4259_ = _args[14];
lean_object* v___y_4260_ = _args[15];
lean_object* v___y_4261_ = _args[16];
lean_object* v___y_4262_ = _args[17];
lean_object* v___y_4263_ = _args[18];
lean_object* v___y_4264_ = _args[19];
lean_object* v___y_4265_ = _args[20];
_start:
{
lean_object* v_res_4266_; 
v_res_4266_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4245_, v_empty_4246_, v_isEmpty_4247_, v_atom_4248_, v_and_4249_, v_or_4250_, v_e_4251_, v_admitConjunct_4252_, v___y_4253_, v___y_4254_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_, v___y_4264_);
lean_dec(v___y_4264_);
lean_dec_ref(v___y_4263_);
lean_dec(v___y_4262_);
lean_dec_ref(v___y_4261_);
lean_dec(v___y_4260_);
lean_dec_ref(v___y_4259_);
lean_dec(v___y_4258_);
lean_dec_ref(v___y_4257_);
lean_dec(v___y_4256_);
lean_dec(v___y_4255_);
lean_dec(v___y_4254_);
lean_dec(v___y_4253_);
return v_res_4266_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(lean_object* v_a_4267_, lean_object* v_v_4268_, lean_object* v_sub_4269_){
_start:
{
lean_object* v___x_4270_; 
v___x_4270_ = l_Lean_Meta_Grind_Formula_Summary_find_x3f___redArg(v_a_4267_, v_sub_4269_);
if (!lean_is_scalar(v___x_4270_))
{
lean_object* v_val_4272_; lean_object* v_lin_4273_; lean_object* v_k_4274_; lean_object* v___x_4275_; 
v_val_4272_ = lean_ctor_get(v___x_4270_, 0);
lean_inc(v_val_4272_);
lean_dec_ref_known(v___x_4270_, 1);
v_lin_4273_ = lean_ctor_get(v_v_4268_, 0);
v_k_4274_ = lean_ctor_get(v_v_4268_, 1);
v___x_4275_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_val_4272_, v_lin_4273_);
if (!lean_is_scalar(v___x_4275_))
{
lean_object* v_val_4277_; lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4289_; 
v_val_4277_ = lean_ctor_get(v___x_4275_, 0);
v_isSharedCheck_4289_ = !lean_is_exclusive(v___x_4275_);
if (v_isSharedCheck_4289_ == 0)
{
v___x_4279_ = v___x_4275_;
v_isShared_4280_ = v_isSharedCheck_4289_;
goto v_resetjp_4278_;
}
else
{
lean_inc(v_val_4277_);
lean_dec(v___x_4275_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4289_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v_snd_4281_; lean_object* v_k_4282_; lean_object* v_atom_4283_; uint8_t v___x_4284_; 
v_snd_4281_ = lean_ctor_get(v_val_4277_, 1);
lean_inc(v_snd_4281_);
lean_dec(v_val_4277_);
v_k_4282_ = lean_ctor_get(v_snd_4281_, 1);
lean_inc(v_k_4282_);
v_atom_4283_ = lean_ctor_get(v_snd_4281_, 2);
lean_inc_ref(v_atom_4283_);
lean_dec(v_snd_4281_);
v___x_4284_ = lean_int_dec_le(v_k_4274_, v_k_4282_);
lean_dec(v_k_4282_);
if (v___x_4284_ == 0)
{
lean_object* v___x_4285_; 
lean_dec_ref(v_atom_4283_);
lean_del_object(v___x_4279_);
v___x_4285_ = lean_box(0);
return v___x_4285_;
}
else
{
lean_object* v___x_4287_; 
if (v_isShared_4280_ == 0)
{
lean_ctor_set(v___x_4279_, 0, v_atom_4283_);
v___x_4287_ = v___x_4279_;
goto v_reusejp_4286_;
}
else
{
lean_object* v_reuseFailAlloc_4288_; 
v_reuseFailAlloc_4288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4288_, 0, v_atom_4283_);
v___x_4287_ = v_reuseFailAlloc_4288_;
goto v_reusejp_4286_;
}
v_reusejp_4286_:
{
return v___x_4287_;
}
}
}
}
else
{
lean_object* v___x_4276_; 
v___x_4276_ = lean_box(0);
return v___x_4276_;
}
}
else
{
lean_object* v___x_4271_; 
v___x_4271_ = lean_box(0);
return v___x_4271_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed(lean_object* v_a_4290_, lean_object* v_v_4291_, lean_object* v_sub_4292_){
_start:
{
lean_object* v_res_4293_; 
v_res_4293_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(v_a_4290_, v_v_4291_, v_sub_4292_);
lean_dec_ref(v_sub_4292_);
lean_dec_ref(v_v_4291_);
lean_dec_ref(v_a_4290_);
return v_res_4293_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(lean_object* v_a_4302_, lean_object* v_e_4303_, lean_object* v_init_4304_, lean_object* v_x_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_){
_start:
{
lean_object* v_d_4318_; 
if (!lean_is_scalar(v_x_4305_))
{
lean_object* v_v_4321_; lean_object* v_l_4322_; lean_object* v_r_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___f_4326_; lean_object* v___x_4327_; 
v_v_4321_ = lean_ctor_get(v_x_4305_, 2);
lean_inc_n(v_v_4321_, 2);
v_l_4322_ = lean_ctor_get(v_x_4305_, 3);
lean_inc(v_l_4322_);
v_r_4323_ = lean_ctor_get(v_x_4305_, 4);
lean_inc(v_r_4323_);
lean_dec_ref_known(v_x_4305_, 5);
v___x_4324_ = lean_box(0);
v___x_4325_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
lean_inc_ref_n(v_a_4302_, 2);
v___f_4326_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4326_, 0, v_a_4302_);
lean_closure_set(v___f_4326_, 1, v_v_4321_);
lean_inc_ref(v_e_4303_);
v___x_4327_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4302_, v_e_4303_, v_init_4304_, v_l_4322_, v___y_4306_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_);
if (lean_ptr_tag(v___x_4327_) == 0)
{
lean_object* v_a_4328_; 
v_a_4328_ = lean_ctor_get(v___x_4327_, 0);
lean_inc(v_a_4328_);
lean_dec_ref_known(v___x_4327_, 1);
if (lean_obj_tag(v_a_4328_) == 0)
{
lean_object* v_a_4329_; 
lean_dec_ref(v___f_4326_);
lean_dec(v_r_4323_);
lean_dec(v_v_4321_);
lean_dec_ref(v_e_4303_);
lean_dec_ref(v_a_4302_);
v_a_4329_ = lean_ctor_get(v_a_4328_, 0);
lean_inc(v_a_4329_);
lean_dec_ref_known(v_a_4328_, 1);
v_d_4318_ = v_a_4329_;
goto v___jp_4317_;
}
else
{
lean_object* v_lin_4330_; lean_object* v_k_4331_; lean_object* v___x_4333_; uint8_t v_isShared_4334_; uint8_t v_isSharedCheck_4362_; 
lean_dec_ref_known(v_a_4328_, 1);
v_lin_4330_ = lean_ctor_get(v_v_4321_, 0);
v_k_4331_ = lean_ctor_get(v_v_4321_, 1);
v_isSharedCheck_4362_ = !lean_is_exclusive(v_v_4321_);
if (v_isSharedCheck_4362_ == 0)
{
lean_object* v_unused_4363_; 
v_unused_4363_ = lean_ctor_get(v_v_4321_, 2);
lean_dec(v_unused_4363_);
v___x_4333_ = v_v_4321_;
v_isShared_4334_ = v_isSharedCheck_4362_;
goto v_resetjp_4332_;
}
else
{
lean_inc(v_k_4331_);
lean_inc(v_lin_4330_);
lean_dec(v_v_4321_);
v___x_4333_ = lean_box(0);
v_isShared_4334_ = v_isSharedCheck_4362_;
goto v_resetjp_4332_;
}
v_resetjp_4332_:
{
lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4338_; 
v___x_4335_ = l_Int_Internal_Linear_Poly_addConst(v_lin_4330_, v_k_4331_);
lean_dec(v_k_4331_);
lean_inc_ref(v_e_4303_);
v___x_4336_ = lean_alloc_ctor(17, 2, 0);
lean_ctor_set(v___x_4336_, 0, v_e_4303_);
lean_ctor_set(v___x_4336_, 1, v___f_4326_);
if (v_isShared_4334_ == 0)
{
lean_ctor_set(v___x_4333_, 2, v___x_4324_);
lean_ctor_set(v___x_4333_, 1, v___x_4336_);
lean_ctor_set(v___x_4333_, 0, v___x_4335_);
v___x_4338_ = v___x_4333_;
goto v_reusejp_4337_;
}
else
{
lean_object* v_reuseFailAlloc_4361_; 
v_reuseFailAlloc_4361_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4361_, 0, v___x_4335_);
lean_ctor_set(v_reuseFailAlloc_4361_, 1, v___x_4336_);
lean_ctor_set(v_reuseFailAlloc_4361_, 2, v___x_4324_);
v___x_4338_ = v_reuseFailAlloc_4361_;
goto v_reusejp_4337_;
}
v_reusejp_4337_:
{
lean_object* v___x_4339_; 
v___x_4339_ = lean_grind_cutsat_assert_le(v___x_4338_, v___y_4306_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_);
if (lean_ptr_tag(v___x_4339_) == 0)
{
lean_object* v___x_4340_; 
lean_dec_ref_known(v___x_4339_, 1);
v___x_4340_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v___y_4306_, v___y_4314_);
if (lean_ptr_tag(v___x_4340_) == 0)
{
lean_object* v_a_4341_; uint8_t v___x_4342_; 
v_a_4341_ = lean_ctor_get(v___x_4340_, 0);
lean_inc(v_a_4341_);
lean_dec_ref_known(v___x_4340_, 1);
v___x_4342_ = lean_unbox(v_a_4341_);
lean_dec(v_a_4341_);
if (v___x_4342_ == 0)
{
v_init_4304_ = v___x_4325_;
v_x_4305_ = v_r_4323_;
goto _start;
}
else
{
lean_object* v___x_4344_; 
lean_dec(v_r_4323_);
lean_dec_ref(v_e_4303_);
lean_dec_ref(v_a_4302_);
v___x_4344_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2));
v_d_4318_ = v___x_4344_;
goto v___jp_4317_;
}
}
else
{
lean_object* v_a_4345_; lean_object* v___x_4347_; uint8_t v_isShared_4348_; uint8_t v_isSharedCheck_4352_; 
lean_dec(v_r_4323_);
lean_dec_ref(v_e_4303_);
lean_dec_ref(v_a_4302_);
v_a_4345_ = lean_ctor_get(v___x_4340_, 0);
v_isSharedCheck_4352_ = !lean_is_exclusive(v___x_4340_);
if (v_isSharedCheck_4352_ == 0)
{
v___x_4347_ = v___x_4340_;
v_isShared_4348_ = v_isSharedCheck_4352_;
goto v_resetjp_4346_;
}
else
{
lean_inc(v_a_4345_);
lean_dec(v___x_4340_);
v___x_4347_ = lean_box(0);
v_isShared_4348_ = v_isSharedCheck_4352_;
goto v_resetjp_4346_;
}
v_resetjp_4346_:
{
lean_object* v___x_4350_; 
if (v_isShared_4348_ == 0)
{
v___x_4350_ = v___x_4347_;
goto v_reusejp_4349_;
}
else
{
lean_object* v_reuseFailAlloc_4351_; 
v_reuseFailAlloc_4351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4351_, 0, v_a_4345_);
v___x_4350_ = v_reuseFailAlloc_4351_;
goto v_reusejp_4349_;
}
v_reusejp_4349_:
{
return v___x_4350_;
}
}
}
}
else
{
lean_object* v_a_4353_; lean_object* v___x_4355_; uint8_t v_isShared_4356_; uint8_t v_isSharedCheck_4360_; 
lean_dec(v_r_4323_);
lean_dec_ref(v_e_4303_);
lean_dec_ref(v_a_4302_);
v_a_4353_ = lean_ctor_get(v___x_4339_, 0);
v_isSharedCheck_4360_ = !lean_is_exclusive(v___x_4339_);
if (v_isSharedCheck_4360_ == 0)
{
v___x_4355_ = v___x_4339_;
v_isShared_4356_ = v_isSharedCheck_4360_;
goto v_resetjp_4354_;
}
else
{
lean_inc(v_a_4353_);
lean_dec(v___x_4339_);
v___x_4355_ = lean_box(0);
v_isShared_4356_ = v_isSharedCheck_4360_;
goto v_resetjp_4354_;
}
v_resetjp_4354_:
{
lean_object* v___x_4358_; 
if (v_isShared_4356_ == 0)
{
v___x_4358_ = v___x_4355_;
goto v_reusejp_4357_;
}
else
{
lean_object* v_reuseFailAlloc_4359_; 
v_reuseFailAlloc_4359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4359_, 0, v_a_4353_);
v___x_4358_ = v_reuseFailAlloc_4359_;
goto v_reusejp_4357_;
}
v_reusejp_4357_:
{
return v___x_4358_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___f_4326_);
lean_dec(v_r_4323_);
lean_dec(v_v_4321_);
lean_dec_ref(v_e_4303_);
lean_dec_ref(v_a_4302_);
return v___x_4327_;
}
}
else
{
lean_object* v___x_4364_; lean_object* v___x_4365_; 
lean_dec_ref(v_e_4303_);
lean_dec_ref(v_a_4302_);
v___x_4364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4364_, 0, v_init_4304_);
v___x_4365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4365_, 0, v___x_4364_);
return v___x_4365_;
}
v___jp_4317_:
{
lean_object* v___x_4319_; lean_object* v___x_4320_; 
v___x_4319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4319_, 0, v_d_4318_);
v___x_4320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4320_, 0, v___x_4319_);
return v___x_4320_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___boxed(lean_object* v_a_4366_, lean_object* v_e_4367_, lean_object* v_init_4368_, lean_object* v_x_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_){
_start:
{
lean_object* v_res_4381_; 
v_res_4381_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4366_, v_e_4367_, v_init_4368_, v_x_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_, v___y_4378_, v___y_4379_);
lean_dec(v___y_4379_);
lean_dec_ref(v___y_4378_);
lean_dec(v___y_4377_);
lean_dec_ref(v___y_4376_);
lean_dec(v___y_4375_);
lean_dec_ref(v___y_4374_);
lean_dec(v___y_4373_);
lean_dec_ref(v___y_4372_);
lean_dec(v___y_4371_);
lean_dec(v___y_4370_);
return v_res_4381_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4(void){
_start:
{
lean_object* v___x_4386_; lean_object* v___x_4387_; 
v___x_4386_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4387_, 0, v___x_4386_);
lean_ctor_set(v___x_4387_, 1, v___x_4386_);
return v___x_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(lean_object* v_e_4388_, lean_object* v_a_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_, lean_object* v_a_4394_, lean_object* v_a_4395_, lean_object* v_a_4396_, lean_object* v_a_4397_, lean_object* v_a_4398_){
_start:
{
lean_object* v___x_4400_; 
v___x_4400_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_4391_);
if (lean_ptr_tag(v___x_4400_) == 0)
{
lean_object* v_a_4401_; lean_object* v___x_4403_; uint8_t v_isShared_4404_; uint8_t v_isSharedCheck_4507_; 
v_a_4401_ = lean_ctor_get(v___x_4400_, 0);
v_isSharedCheck_4507_ = !lean_is_exclusive(v___x_4400_);
if (v_isSharedCheck_4507_ == 0)
{
v___x_4403_ = v___x_4400_;
v_isShared_4404_ = v_isSharedCheck_4507_;
goto v_resetjp_4402_;
}
else
{
lean_inc(v_a_4401_);
lean_dec(v___x_4400_);
v___x_4403_ = lean_box(0);
v_isShared_4404_ = v_isSharedCheck_4507_;
goto v_resetjp_4402_;
}
v_resetjp_4402_:
{
uint8_t v_lia_4405_; 
v_lia_4405_ = lean_ctor_get_uint8(v_a_4401_, sizeof(void*)*19 + 25);
lean_dec(v_a_4401_);
if (v_lia_4405_ == 0)
{
lean_object* v___x_4406_; lean_object* v___x_4408_; 
lean_dec_ref(v_e_4388_);
v___x_4406_ = lean_box(0);
if (v_isShared_4404_ == 0)
{
lean_ctor_set(v___x_4403_, 0, v___x_4406_);
v___x_4408_ = v___x_4403_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4409_; 
v_reuseFailAlloc_4409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4409_, 0, v___x_4406_);
v___x_4408_ = v_reuseFailAlloc_4409_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
return v___x_4408_;
}
}
else
{
lean_object* v___x_4410_; 
lean_del_object(v___x_4403_);
v___x_4410_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_4389_, v_a_4397_);
if (lean_ptr_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4498_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
v_isSharedCheck_4498_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4498_ == 0)
{
v___x_4413_ = v___x_4410_;
v_isShared_4414_ = v_isSharedCheck_4498_;
goto v_resetjp_4412_;
}
else
{
lean_inc(v_a_4411_);
lean_dec(v___x_4410_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4498_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
uint8_t v___x_4415_; 
v___x_4415_ = lean_unbox(v_a_4411_);
if (v___x_4415_ == 0)
{
lean_object* v___x_4416_; lean_object* v___f_4417_; lean_object* v___x_4418_; 
lean_del_object(v___x_4413_);
v___x_4416_ = lean_box(v_lia_4405_);
v___f_4417_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4417_, 0, v_a_4411_);
lean_closure_set(v___f_4417_, 1, v___x_4416_);
v___x_4418_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_4388_, v_a_4389_);
if (lean_ptr_tag(v___x_4418_) == 0)
{
lean_object* v_a_4419_; lean_object* v___f_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; 
v_a_4419_ = lean_ctor_get(v___x_4418_, 0);
lean_inc(v_a_4419_);
lean_dec_ref_known(v___x_4418_, 1);
v___f_4420_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed), 15, 1);
lean_closure_set(v___f_4420_, 0, v_a_4419_);
v___x_4421_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0));
v___x_4422_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_4423_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1));
v___x_4424_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2));
v___x_4425_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3));
v___x_4426_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4427_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4);
v___x_4428_ = lean_st_mk_ref(v___x_4427_);
v___x_4429_ = lean_st_mk_ref(v___x_4426_);
lean_inc_ref(v_e_4388_);
v___x_4430_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v___x_4421_, v___x_4422_, v___f_4417_, v___f_4420_, v___x_4423_, v___x_4424_, v_e_4388_, v___x_4425_, v___x_4429_, v___x_4428_, v_a_4389_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_, v_a_4396_, v_a_4397_, v_a_4398_);
if (lean_ptr_tag(v___x_4430_) == 0)
{
lean_object* v_a_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; 
v_a_4431_ = lean_ctor_get(v___x_4430_, 0);
lean_inc(v_a_4431_);
lean_dec_ref_known(v___x_4430_, 1);
v___x_4432_ = lean_st_ref_get(v___x_4429_);
lean_dec(v___x_4429_);
lean_dec(v___x_4432_);
v___x_4433_ = lean_st_ref_get(v___x_4428_);
lean_dec(v___x_4428_);
lean_dec(v___x_4433_);
v___x_4434_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_4389_, v_a_4397_);
if (lean_ptr_tag(v___x_4434_) == 0)
{
lean_object* v_a_4435_; lean_object* v___x_4437_; uint8_t v_isShared_4438_; uint8_t v_isSharedCheck_4469_; 
v_a_4435_ = lean_ctor_get(v___x_4434_, 0);
v_isSharedCheck_4469_ = !lean_is_exclusive(v___x_4434_);
if (v_isSharedCheck_4469_ == 0)
{
v___x_4437_ = v___x_4434_;
v_isShared_4438_ = v_isSharedCheck_4469_;
goto v_resetjp_4436_;
}
else
{
lean_inc(v_a_4435_);
lean_dec(v___x_4434_);
v___x_4437_ = lean_box(0);
v_isShared_4438_ = v_isSharedCheck_4469_;
goto v_resetjp_4436_;
}
v_resetjp_4436_:
{
uint8_t v___x_4439_; 
v___x_4439_ = lean_unbox(v_a_4435_);
lean_dec(v_a_4435_);
if (v___x_4439_ == 0)
{
lean_object* v_root_4440_; lean_object* v_ordered_4441_; lean_object* v___x_4442_; lean_object* v_a_4444_; lean_object* v___x_4453_; lean_object* v___x_4454_; 
v_root_4440_ = lean_ctor_get(v_a_4431_, 0);
v_ordered_4441_ = lean_ctor_get(v_root_4440_, 0);
lean_inc(v_ordered_4441_);
v___x_4442_ = lean_box(0);
v___x_4453_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
v___x_4454_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4431_, v_e_4388_, v___x_4453_, v_ordered_4441_, v_a_4389_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_, v_a_4396_, v_a_4397_, v_a_4398_);
if (lean_ptr_tag(v___x_4454_) == 0)
{
lean_object* v_a_4455_; lean_object* v_a_4456_; 
v_a_4455_ = lean_ctor_get(v___x_4454_, 0);
lean_inc(v_a_4455_);
lean_dec_ref_known(v___x_4454_, 1);
v_a_4456_ = lean_ctor_get(v_a_4455_, 0);
lean_inc(v_a_4456_);
lean_dec(v_a_4455_);
v_a_4444_ = v_a_4456_;
goto v___jp_4443_;
}
else
{
lean_object* v_a_4457_; lean_object* v___x_4459_; uint8_t v_isShared_4460_; uint8_t v_isSharedCheck_4464_; 
lean_del_object(v___x_4437_);
v_a_4457_ = lean_ctor_get(v___x_4454_, 0);
v_isSharedCheck_4464_ = !lean_is_exclusive(v___x_4454_);
if (v_isSharedCheck_4464_ == 0)
{
v___x_4459_ = v___x_4454_;
v_isShared_4460_ = v_isSharedCheck_4464_;
goto v_resetjp_4458_;
}
else
{
lean_inc(v_a_4457_);
lean_dec(v___x_4454_);
v___x_4459_ = lean_box(0);
v_isShared_4460_ = v_isSharedCheck_4464_;
goto v_resetjp_4458_;
}
v_resetjp_4458_:
{
lean_object* v___x_4462_; 
if (v_isShared_4460_ == 0)
{
v___x_4462_ = v___x_4459_;
goto v_reusejp_4461_;
}
else
{
lean_object* v_reuseFailAlloc_4463_; 
v_reuseFailAlloc_4463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4463_, 0, v_a_4457_);
v___x_4462_ = v_reuseFailAlloc_4463_;
goto v_reusejp_4461_;
}
v_reusejp_4461_:
{
return v___x_4462_;
}
}
}
v___jp_4443_:
{
lean_object* v_fst_4445_; 
v_fst_4445_ = lean_ctor_get(v_a_4444_, 0);
lean_inc(v_fst_4445_);
lean_dec_ref(v_a_4444_);
if (!lean_is_scalar(v_fst_4445_))
{
lean_object* v_val_4449_; lean_object* v___x_4451_; 
v_val_4449_ = lean_ctor_get(v_fst_4445_, 0);
lean_inc(v_val_4449_);
lean_dec_ref_known(v_fst_4445_, 1);
if (v_isShared_4438_ == 0)
{
lean_ctor_set(v___x_4437_, 0, v_val_4449_);
v___x_4451_ = v___x_4437_;
goto v_reusejp_4450_;
}
else
{
lean_object* v_reuseFailAlloc_4452_; 
v_reuseFailAlloc_4452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4452_, 0, v_val_4449_);
v___x_4451_ = v_reuseFailAlloc_4452_;
goto v_reusejp_4450_;
}
v_reusejp_4450_:
{
return v___x_4451_;
}
}
else
{
lean_object* v___x_4447_; 
if (v_isShared_4438_ == 0)
{
lean_ctor_set(v___x_4437_, 0, v___x_4442_);
v___x_4447_ = v___x_4437_;
goto v_reusejp_4446_;
}
else
{
lean_object* v_reuseFailAlloc_4448_; 
v_reuseFailAlloc_4448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4448_, 0, v___x_4442_);
v___x_4447_ = v_reuseFailAlloc_4448_;
goto v_reusejp_4446_;
}
v_reusejp_4446_:
{
return v___x_4447_;
}
}
}
}
else
{
lean_object* v___x_4465_; lean_object* v___x_4467_; 
lean_dec(v_a_4431_);
lean_dec_ref(v_e_4388_);
v___x_4465_ = lean_box(0);
if (v_isShared_4438_ == 0)
{
lean_ctor_set(v___x_4437_, 0, v___x_4465_);
v___x_4467_ = v___x_4437_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4468_; 
v_reuseFailAlloc_4468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4468_, 0, v___x_4465_);
v___x_4467_ = v_reuseFailAlloc_4468_;
goto v_reusejp_4466_;
}
v_reusejp_4466_:
{
return v___x_4467_;
}
}
}
}
else
{
lean_object* v_a_4470_; lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4477_; 
lean_dec(v_a_4431_);
lean_dec_ref(v_e_4388_);
v_a_4470_ = lean_ctor_get(v___x_4434_, 0);
v_isSharedCheck_4477_ = !lean_is_exclusive(v___x_4434_);
if (v_isSharedCheck_4477_ == 0)
{
v___x_4472_ = v___x_4434_;
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_a_4470_);
lean_dec(v___x_4434_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4475_; 
if (v_isShared_4473_ == 0)
{
v___x_4475_ = v___x_4472_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4476_; 
v_reuseFailAlloc_4476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4476_, 0, v_a_4470_);
v___x_4475_ = v_reuseFailAlloc_4476_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
return v___x_4475_;
}
}
}
}
else
{
lean_object* v_a_4478_; lean_object* v___x_4480_; uint8_t v_isShared_4481_; uint8_t v_isSharedCheck_4485_; 
lean_dec(v___x_4429_);
lean_dec(v___x_4428_);
lean_dec_ref(v_e_4388_);
v_a_4478_ = lean_ctor_get(v___x_4430_, 0);
v_isSharedCheck_4485_ = !lean_is_exclusive(v___x_4430_);
if (v_isSharedCheck_4485_ == 0)
{
v___x_4480_ = v___x_4430_;
v_isShared_4481_ = v_isSharedCheck_4485_;
goto v_resetjp_4479_;
}
else
{
lean_inc(v_a_4478_);
lean_dec(v___x_4430_);
v___x_4480_ = lean_box(0);
v_isShared_4481_ = v_isSharedCheck_4485_;
goto v_resetjp_4479_;
}
v_resetjp_4479_:
{
lean_object* v___x_4483_; 
if (v_isShared_4481_ == 0)
{
v___x_4483_ = v___x_4480_;
goto v_reusejp_4482_;
}
else
{
lean_object* v_reuseFailAlloc_4484_; 
v_reuseFailAlloc_4484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4484_, 0, v_a_4478_);
v___x_4483_ = v_reuseFailAlloc_4484_;
goto v_reusejp_4482_;
}
v_reusejp_4482_:
{
return v___x_4483_;
}
}
}
}
else
{
lean_object* v_a_4486_; lean_object* v___x_4488_; uint8_t v_isShared_4489_; uint8_t v_isSharedCheck_4493_; 
lean_dec_ref(v___f_4417_);
lean_dec_ref(v_e_4388_);
v_a_4486_ = lean_ctor_get(v___x_4418_, 0);
v_isSharedCheck_4493_ = !lean_is_exclusive(v___x_4418_);
if (v_isSharedCheck_4493_ == 0)
{
v___x_4488_ = v___x_4418_;
v_isShared_4489_ = v_isSharedCheck_4493_;
goto v_resetjp_4487_;
}
else
{
lean_inc(v_a_4486_);
lean_dec(v___x_4418_);
v___x_4488_ = lean_box(0);
v_isShared_4489_ = v_isSharedCheck_4493_;
goto v_resetjp_4487_;
}
v_resetjp_4487_:
{
lean_object* v___x_4491_; 
if (v_isShared_4489_ == 0)
{
v___x_4491_ = v___x_4488_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4492_; 
v_reuseFailAlloc_4492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4492_, 0, v_a_4486_);
v___x_4491_ = v_reuseFailAlloc_4492_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
return v___x_4491_;
}
}
}
}
else
{
lean_object* v___x_4494_; lean_object* v___x_4496_; 
lean_dec(v_a_4411_);
lean_dec_ref(v_e_4388_);
v___x_4494_ = lean_box(0);
if (v_isShared_4414_ == 0)
{
lean_ctor_set(v___x_4413_, 0, v___x_4494_);
v___x_4496_ = v___x_4413_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4497_; 
v_reuseFailAlloc_4497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4497_, 0, v___x_4494_);
v___x_4496_ = v_reuseFailAlloc_4497_;
goto v_reusejp_4495_;
}
v_reusejp_4495_:
{
return v___x_4496_;
}
}
}
}
else
{
lean_object* v_a_4499_; lean_object* v___x_4501_; uint8_t v_isShared_4502_; uint8_t v_isSharedCheck_4506_; 
lean_dec_ref(v_e_4388_);
v_a_4499_ = lean_ctor_get(v___x_4410_, 0);
v_isSharedCheck_4506_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4506_ == 0)
{
v___x_4501_ = v___x_4410_;
v_isShared_4502_ = v_isSharedCheck_4506_;
goto v_resetjp_4500_;
}
else
{
lean_inc(v_a_4499_);
lean_dec(v___x_4410_);
v___x_4501_ = lean_box(0);
v_isShared_4502_ = v_isSharedCheck_4506_;
goto v_resetjp_4500_;
}
v_resetjp_4500_:
{
lean_object* v___x_4504_; 
if (v_isShared_4502_ == 0)
{
v___x_4504_ = v___x_4501_;
goto v_reusejp_4503_;
}
else
{
lean_object* v_reuseFailAlloc_4505_; 
v_reuseFailAlloc_4505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4505_, 0, v_a_4499_);
v___x_4504_ = v_reuseFailAlloc_4505_;
goto v_reusejp_4503_;
}
v_reusejp_4503_:
{
return v___x_4504_;
}
}
}
}
}
}
else
{
lean_object* v_a_4508_; lean_object* v___x_4510_; uint8_t v_isShared_4511_; uint8_t v_isSharedCheck_4515_; 
lean_dec_ref(v_e_4388_);
v_a_4508_ = lean_ctor_get(v___x_4400_, 0);
v_isSharedCheck_4515_ = !lean_is_exclusive(v___x_4400_);
if (v_isSharedCheck_4515_ == 0)
{
v___x_4510_ = v___x_4400_;
v_isShared_4511_ = v_isSharedCheck_4515_;
goto v_resetjp_4509_;
}
else
{
lean_inc(v_a_4508_);
lean_dec(v___x_4400_);
v___x_4510_ = lean_box(0);
v_isShared_4511_ = v_isSharedCheck_4515_;
goto v_resetjp_4509_;
}
v_resetjp_4509_:
{
lean_object* v___x_4513_; 
if (v_isShared_4511_ == 0)
{
v___x_4513_ = v___x_4510_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v_a_4508_);
v___x_4513_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
return v___x_4513_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___boxed(lean_object* v_e_4516_, lean_object* v_a_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_){
_start:
{
lean_object* v_res_4528_; 
v_res_4528_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(v_e_4516_, v_a_4517_, v_a_4518_, v_a_4519_, v_a_4520_, v_a_4521_, v_a_4522_, v_a_4523_, v_a_4524_, v_a_4525_, v_a_4526_);
lean_dec(v_a_4526_);
lean_dec_ref(v_a_4525_);
lean_dec(v_a_4524_);
lean_dec_ref(v_a_4523_);
lean_dec(v_a_4522_);
lean_dec_ref(v_a_4521_);
lean_dec(v_a_4520_);
lean_dec_ref(v_a_4519_);
lean_dec(v_a_4518_);
lean_dec(v_a_4517_);
return v_res_4528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(lean_object* v_00_u03c3_4529_, lean_object* v_x_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_){
_start:
{
lean_object* v___x_4544_; 
v___x_4544_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
return v___x_4544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___boxed(lean_object* v_00_u03c3_4545_, lean_object* v_x_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_){
_start:
{
lean_object* v_res_4560_; 
v_res_4560_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(v_00_u03c3_4545_, v_x_4546_, v___y_4547_, v___y_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_, v___y_4556_, v___y_4557_, v___y_4558_);
lean_dec(v___y_4558_);
lean_dec_ref(v___y_4557_);
lean_dec(v___y_4556_);
lean_dec_ref(v___y_4555_);
lean_dec(v___y_4554_);
lean_dec_ref(v___y_4553_);
lean_dec(v___y_4552_);
lean_dec_ref(v___y_4551_);
lean_dec(v___y_4550_);
lean_dec(v___y_4549_);
lean_dec(v___y_4548_);
lean_dec(v___y_4547_);
return v_res_4560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(lean_object* v_00_u03c3_4561_, lean_object* v_canContribute_4562_, lean_object* v_empty_4563_, lean_object* v_isEmpty_4564_, lean_object* v_atom_4565_, lean_object* v_and_4566_, lean_object* v_or_4567_, lean_object* v_e_4568_, lean_object* v_admitConjunct_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_){
_start:
{
lean_object* v___x_4583_; 
v___x_4583_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4562_, v_empty_4563_, v_isEmpty_4564_, v_atom_4565_, v_and_4566_, v_or_4567_, v_e_4568_, v_admitConjunct_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_, v___y_4579_, v___y_4580_, v___y_4581_);
return v___x_4583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_4584_ = _args[0];
lean_object* v_canContribute_4585_ = _args[1];
lean_object* v_empty_4586_ = _args[2];
lean_object* v_isEmpty_4587_ = _args[3];
lean_object* v_atom_4588_ = _args[4];
lean_object* v_and_4589_ = _args[5];
lean_object* v_or_4590_ = _args[6];
lean_object* v_e_4591_ = _args[7];
lean_object* v_admitConjunct_4592_ = _args[8];
lean_object* v___y_4593_ = _args[9];
lean_object* v___y_4594_ = _args[10];
lean_object* v___y_4595_ = _args[11];
lean_object* v___y_4596_ = _args[12];
lean_object* v___y_4597_ = _args[13];
lean_object* v___y_4598_ = _args[14];
lean_object* v___y_4599_ = _args[15];
lean_object* v___y_4600_ = _args[16];
lean_object* v___y_4601_ = _args[17];
lean_object* v___y_4602_ = _args[18];
lean_object* v___y_4603_ = _args[19];
lean_object* v___y_4604_ = _args[20];
lean_object* v___y_4605_ = _args[21];
_start:
{
lean_object* v_res_4606_; 
v_res_4606_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(v_00_u03c3_4584_, v_canContribute_4585_, v_empty_4586_, v_isEmpty_4587_, v_atom_4588_, v_and_4589_, v_or_4590_, v_e_4591_, v_admitConjunct_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_, v___y_4604_);
lean_dec(v___y_4604_);
lean_dec_ref(v___y_4603_);
lean_dec(v___y_4602_);
lean_dec_ref(v___y_4601_);
lean_dec(v___y_4600_);
lean_dec_ref(v___y_4599_);
lean_dec(v___y_4598_);
lean_dec_ref(v___y_4597_);
lean_dec(v___y_4596_);
lean_dec(v___y_4595_);
lean_dec(v___y_4594_);
lean_dec(v___y_4593_);
return v_res_4606_;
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
