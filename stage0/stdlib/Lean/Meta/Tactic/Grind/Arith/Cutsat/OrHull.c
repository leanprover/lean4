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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_bootstrapRelationExpr(lean_object*);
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
if (lean_obj_tag(v_t_11_) == 0)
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
if (lean_obj_tag(v_l_15_) == 0)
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
if (lean_obj_tag(v_l_44_) == 0)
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
if (lean_obj_tag(v_r_45_) == 0)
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
if (lean_obj_tag(v_l_107_) == 0)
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
if (lean_obj_tag(v_r_136_) == 0)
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
if (lean_obj_tag(v_r_16_) == 0)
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
if (lean_obj_tag(v_l_183_) == 0)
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
if (lean_obj_tag(v_r_184_) == 0)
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
if (lean_obj_tag(v_l_247_) == 0)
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
if (lean_obj_tag(v_r_264_) == 0)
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
if (lean_obj_tag(v_x_336_) == 0)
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
lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_385_; 
lean_inc_ref(v_es_341_);
v_isSharedCheck_385_ = !lean_is_exclusive(v_x_336_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; 
v_unused_386_ = lean_ctor_get(v_x_336_, 0);
lean_dec(v_unused_386_);
v___x_348_ = v_x_336_;
v_isShared_349_ = v_isSharedCheck_385_;
goto v_resetjp_347_;
}
else
{
lean_dec(v_x_336_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_385_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v_v_350_; lean_object* v___x_351_; lean_object* v_xs_x27_352_; lean_object* v___y_354_; 
v_v_350_ = lean_array_fget(v_es_341_, v_j_344_);
v___x_351_ = lean_box(0);
v_xs_x27_352_ = lean_array_fset(v_es_341_, v_j_344_, v___x_351_);
switch(lean_obj_tag(v_v_350_))
{
case 0:
{
lean_object* v_key_359_; lean_object* v_val_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_370_; 
v_key_359_ = lean_ctor_get(v_v_350_, 0);
v_val_360_ = lean_ctor_get(v_v_350_, 1);
v_isSharedCheck_370_ = !lean_is_exclusive(v_v_350_);
if (v_isSharedCheck_370_ == 0)
{
v___x_362_ = v_v_350_;
v_isShared_363_ = v_isSharedCheck_370_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_val_360_);
lean_inc(v_key_359_);
lean_dec(v_v_350_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_370_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
uint8_t v___x_364_; 
v___x_364_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_339_, v_key_359_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; lean_object* v___x_366_; 
lean_del_object(v___x_362_);
v___x_365_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_359_, v_val_360_, v_x_339_, v_x_340_);
v___x_366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
v___y_354_ = v___x_366_;
goto v___jp_353_;
}
else
{
lean_object* v___x_368_; 
lean_dec(v_val_360_);
lean_dec(v_key_359_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v_x_340_);
lean_ctor_set(v___x_362_, 0, v_x_339_);
v___x_368_ = v___x_362_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_x_339_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_x_340_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
v___y_354_ = v___x_368_;
goto v___jp_353_;
}
}
}
}
case 1:
{
lean_object* v_node_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_383_; 
v_node_371_ = lean_ctor_get(v_v_350_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v_v_350_);
if (v_isSharedCheck_383_ == 0)
{
v___x_373_ = v_v_350_;
v_isShared_374_ = v_isSharedCheck_383_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_node_371_);
lean_dec(v_v_350_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_383_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
size_t v___x_375_; size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_375_ = ((size_t)5ULL);
v___x_376_ = lean_usize_shift_right(v_x_337_, v___x_375_);
v___x_377_ = ((size_t)1ULL);
v___x_378_ = lean_usize_add(v_x_338_, v___x_377_);
v___x_379_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_node_371_, v___x_376_, v___x_378_, v_x_339_, v_x_340_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v___x_379_);
v___x_381_ = v___x_373_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
v___y_354_ = v___x_381_;
goto v___jp_353_;
}
}
}
default: 
{
lean_object* v___x_384_; 
v___x_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_384_, 0, v_x_339_);
lean_ctor_set(v___x_384_, 1, v_x_340_);
v___y_354_ = v___x_384_;
goto v___jp_353_;
}
}
v___jp_353_:
{
lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_355_ = lean_array_fset(v_xs_x27_352_, v_j_344_, v___y_354_);
lean_dec(v_j_344_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 0, v___x_355_);
v___x_357_ = v___x_348_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
}
else
{
lean_object* v_ks_387_; lean_object* v_vs_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_406_; 
v_ks_387_ = lean_ctor_get(v_x_336_, 0);
v_vs_388_ = lean_ctor_get(v_x_336_, 1);
v_isSharedCheck_406_ = !lean_is_exclusive(v_x_336_);
if (v_isSharedCheck_406_ == 0)
{
v___x_390_ = v_x_336_;
v_isShared_391_ = v_isSharedCheck_406_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_vs_388_);
lean_inc(v_ks_387_);
lean_dec(v_x_336_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_406_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_393_; 
if (v_isShared_391_ == 0)
{
v___x_393_ = v___x_390_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v_ks_387_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_vs_388_);
v___x_393_ = v_reuseFailAlloc_405_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v_newNode_394_; size_t v___x_395_; uint8_t v___x_396_; 
v_newNode_394_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(v___x_393_, v_x_339_, v_x_340_);
v___x_395_ = ((size_t)7ULL);
v___x_396_ = lean_usize_dec_le(v___x_395_, v_x_338_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_397_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_394_);
v___x_398_ = lean_unsigned_to_nat(4u);
v___x_399_ = lean_nat_dec_lt(v___x_397_, v___x_398_);
lean_dec(v___x_397_);
if (v___x_399_ == 0)
{
lean_object* v_ks_400_; lean_object* v_vs_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_ks_400_ = lean_ctor_get(v_newNode_394_, 0);
lean_inc_ref(v_ks_400_);
v_vs_401_ = lean_ctor_get(v_newNode_394_, 1);
lean_inc_ref(v_vs_401_);
lean_dec_ref(v_newNode_394_);
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___closed__0);
v___x_404_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_x_338_, v_ks_400_, v_vs_401_, v___x_402_, v___x_403_);
lean_dec_ref(v_vs_401_);
lean_dec_ref(v_ks_400_);
return v___x_404_;
}
else
{
return v_newNode_394_;
}
}
else
{
return v_newNode_394_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(size_t v_depth_407_, lean_object* v_keys_408_, lean_object* v_vals_409_, lean_object* v_i_410_, lean_object* v_entries_411_){
_start:
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = lean_array_get_size(v_keys_408_);
v___x_413_ = lean_nat_dec_lt(v_i_410_, v___x_412_);
if (v___x_413_ == 0)
{
lean_dec(v_i_410_);
return v_entries_411_;
}
else
{
lean_object* v_k_414_; lean_object* v_v_415_; uint64_t v___x_416_; size_t v_h_417_; size_t v___x_418_; lean_object* v___x_419_; size_t v___x_420_; size_t v___x_421_; size_t v___x_422_; size_t v_h_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v_k_414_ = lean_array_fget_borrowed(v_keys_408_, v_i_410_);
v_v_415_ = lean_array_fget_borrowed(v_vals_409_, v_i_410_);
v___x_416_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_k_414_);
v_h_417_ = lean_uint64_to_usize(v___x_416_);
v___x_418_ = ((size_t)5ULL);
v___x_419_ = lean_unsigned_to_nat(1u);
v___x_420_ = ((size_t)1ULL);
v___x_421_ = lean_usize_sub(v_depth_407_, v___x_420_);
v___x_422_ = lean_usize_mul(v___x_418_, v___x_421_);
v_h_423_ = lean_usize_shift_right(v_h_417_, v___x_422_);
v___x_424_ = lean_nat_add(v_i_410_, v___x_419_);
lean_dec(v_i_410_);
lean_inc(v_v_415_);
lean_inc(v_k_414_);
v___x_425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_entries_411_, v_h_423_, v_depth_407_, v_k_414_, v_v_415_);
v_i_410_ = v___x_424_;
v_entries_411_ = v___x_425_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_depth_427_, lean_object* v_keys_428_, lean_object* v_vals_429_, lean_object* v_i_430_, lean_object* v_entries_431_){
_start:
{
size_t v_depth_boxed_432_; lean_object* v_res_433_; 
v_depth_boxed_432_ = lean_unbox_usize(v_depth_427_);
lean_dec(v_depth_427_);
v_res_433_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_depth_boxed_432_, v_keys_428_, v_vals_429_, v_i_430_, v_entries_431_);
lean_dec_ref(v_vals_429_);
lean_dec_ref(v_keys_428_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg___boxed(lean_object* v_x_434_, lean_object* v_x_435_, lean_object* v_x_436_, lean_object* v_x_437_, lean_object* v_x_438_){
_start:
{
size_t v_x_1931__boxed_439_; size_t v_x_1932__boxed_440_; lean_object* v_res_441_; 
v_x_1931__boxed_439_ = lean_unbox_usize(v_x_435_);
lean_dec(v_x_435_);
v_x_1932__boxed_440_ = lean_unbox_usize(v_x_436_);
lean_dec(v_x_436_);
v_res_441_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_434_, v_x_1931__boxed_439_, v_x_1932__boxed_440_, v_x_437_, v_x_438_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(lean_object* v_x_442_, lean_object* v_x_443_, lean_object* v_x_444_){
_start:
{
uint64_t v___x_445_; size_t v___x_446_; size_t v___x_447_; lean_object* v___x_448_; 
v___x_445_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_443_);
v___x_446_ = lean_uint64_to_usize(v___x_445_);
v___x_447_ = ((size_t)1ULL);
v___x_448_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_442_, v___x_446_, v___x_447_, v_x_443_, v_x_444_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(lean_object* v_s_449_, lean_object* v_i_450_, lean_object* v_b_451_){
_start:
{
lean_object* v_ordered_452_; lean_object* v_index_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_463_; 
v_ordered_452_ = lean_ctor_get(v_s_449_, 0);
v_index_453_ = lean_ctor_get(v_s_449_, 1);
v_isSharedCheck_463_ = !lean_is_exclusive(v_s_449_);
if (v_isSharedCheck_463_ == 0)
{
v___x_455_ = v_s_449_;
v_isShared_456_ = v_isSharedCheck_463_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_index_453_);
lean_inc(v_ordered_452_);
lean_dec(v_s_449_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_463_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v_lin_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_461_; 
v_lin_457_ = lean_ctor_get(v_b_451_, 0);
lean_inc_ref(v_lin_457_);
lean_inc(v_i_450_);
v___x_458_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_i_450_, v_b_451_, v_ordered_452_);
v___x_459_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(v_index_453_, v_lin_457_, v_i_450_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 1, v___x_459_);
lean_ctor_set(v___x_455_, 0, v___x_458_);
v___x_461_ = v___x_455_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_458_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v___x_459_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0(lean_object* v_00_u03b2_464_, lean_object* v_k_465_, lean_object* v_v_466_, lean_object* v_t_467_, lean_object* v_hl_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__0___redArg(v_k_465_, v_v_466_, v_t_467_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1(lean_object* v_00_u03b2_470_, lean_object* v_x_471_, lean_object* v_x_472_, lean_object* v_x_473_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1___redArg(v_x_471_, v_x_472_, v_x_473_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(lean_object* v_00_u03b2_475_, lean_object* v_x_476_, size_t v_x_477_, size_t v_x_478_, lean_object* v_x_479_, lean_object* v_x_480_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___redArg(v_x_476_, v_x_477_, v_x_478_, v_x_479_, v_x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1___boxed(lean_object* v_00_u03b2_482_, lean_object* v_x_483_, lean_object* v_x_484_, lean_object* v_x_485_, lean_object* v_x_486_, lean_object* v_x_487_){
_start:
{
size_t v_x_2125__boxed_488_; size_t v_x_2126__boxed_489_; lean_object* v_res_490_; 
v_x_2125__boxed_488_ = lean_unbox_usize(v_x_484_);
lean_dec(v_x_484_);
v_x_2126__boxed_489_ = lean_unbox_usize(v_x_485_);
lean_dec(v_x_485_);
v_res_490_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1(v_00_u03b2_482_, v_x_483_, v_x_2125__boxed_488_, v_x_2126__boxed_489_, v_x_486_, v_x_487_);
return v_res_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_491_, lean_object* v_n_492_, lean_object* v_k_493_, lean_object* v_v_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2___redArg(v_n_492_, v_k_493_, v_v_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_496_, size_t v_depth_497_, lean_object* v_keys_498_, lean_object* v_vals_499_, lean_object* v_heq_500_, lean_object* v_i_501_, lean_object* v_entries_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___redArg(v_depth_497_, v_keys_498_, v_vals_499_, v_i_501_, v_entries_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_504_, lean_object* v_depth_505_, lean_object* v_keys_506_, lean_object* v_vals_507_, lean_object* v_heq_508_, lean_object* v_i_509_, lean_object* v_entries_510_){
_start:
{
size_t v_depth_boxed_511_; lean_object* v_res_512_; 
v_depth_boxed_511_ = lean_unbox_usize(v_depth_505_);
lean_dec(v_depth_505_);
v_res_512_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__3(v_00_u03b2_504_, v_depth_boxed_511_, v_keys_506_, v_vals_507_, v_heq_508_, v_i_509_, v_entries_510_);
lean_dec_ref(v_vals_507_);
lean_dec_ref(v_keys_506_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_513_, lean_object* v_x_514_, lean_object* v_x_515_, lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt_spec__1_spec__1_spec__2_spec__3___redArg(v_x_514_, v_x_515_, v_x_516_, v_x_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(lean_object* v_t_519_, lean_object* v_k_520_){
_start:
{
if (lean_obj_tag(v_t_519_) == 0)
{
lean_object* v_k_521_; lean_object* v_v_522_; lean_object* v_l_523_; lean_object* v_r_524_; uint8_t v___x_525_; 
v_k_521_ = lean_ctor_get(v_t_519_, 1);
v_v_522_ = lean_ctor_get(v_t_519_, 2);
v_l_523_ = lean_ctor_get(v_t_519_, 3);
v_r_524_ = lean_ctor_get(v_t_519_, 4);
v___x_525_ = lean_int_dec_lt(v_k_520_, v_k_521_);
if (v___x_525_ == 0)
{
uint8_t v___x_526_; 
v___x_526_ = lean_int_dec_eq(v_k_520_, v_k_521_);
if (v___x_526_ == 0)
{
v_t_519_ = v_r_524_;
goto _start;
}
else
{
lean_object* v___x_528_; 
lean_inc(v_v_522_);
v___x_528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_528_, 0, v_v_522_);
return v___x_528_;
}
}
else
{
v_t_519_ = v_l_523_;
goto _start;
}
}
else
{
lean_object* v___x_530_; 
v___x_530_ = lean_box(0);
return v___x_530_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg___boxed(lean_object* v_t_531_, lean_object* v_k_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_531_, v_k_532_);
lean_dec(v_k_532_);
lean_dec(v_t_531_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_534_, lean_object* v_vals_535_, lean_object* v_i_536_, lean_object* v_k_537_){
_start:
{
lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_538_ = lean_array_get_size(v_keys_534_);
v___x_539_ = lean_nat_dec_lt(v_i_536_, v___x_538_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; 
lean_dec(v_i_536_);
v___x_540_ = lean_box(0);
return v___x_540_;
}
else
{
lean_object* v_k_x27_541_; uint8_t v___x_542_; 
v_k_x27_541_ = lean_array_fget_borrowed(v_keys_534_, v_i_536_);
v___x_542_ = l_Int_Internal_Linear_instBEqPoly_beq(v_k_537_, v_k_x27_541_);
if (v___x_542_ == 0)
{
lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_543_ = lean_unsigned_to_nat(1u);
v___x_544_ = lean_nat_add(v_i_536_, v___x_543_);
lean_dec(v_i_536_);
v_i_536_ = v___x_544_;
goto _start;
}
else
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_array_fget_borrowed(v_vals_535_, v_i_536_);
lean_dec(v_i_536_);
lean_inc(v___x_546_);
v___x_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
return v___x_547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_548_, lean_object* v_vals_549_, lean_object* v_i_550_, lean_object* v_k_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_548_, v_vals_549_, v_i_550_, v_k_551_);
lean_dec_ref(v_k_551_);
lean_dec_ref(v_vals_549_);
lean_dec_ref(v_keys_548_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_553_, size_t v_x_554_, lean_object* v_x_555_){
_start:
{
if (lean_obj_tag(v_x_553_) == 0)
{
lean_object* v_es_556_; lean_object* v___x_557_; size_t v___x_558_; size_t v___x_559_; lean_object* v_j_560_; lean_object* v___x_561_; 
v_es_556_ = lean_ctor_get(v_x_553_, 0);
v___x_557_ = lean_box(2);
v___x_558_ = ((size_t)31ULL);
v___x_559_ = lean_usize_land(v_x_554_, v___x_558_);
v_j_560_ = lean_usize_to_nat(v___x_559_);
v___x_561_ = lean_array_get_borrowed(v___x_557_, v_es_556_, v_j_560_);
lean_dec(v_j_560_);
switch(lean_obj_tag(v___x_561_))
{
case 0:
{
lean_object* v_key_562_; lean_object* v_val_563_; uint8_t v___x_564_; 
v_key_562_ = lean_ctor_get(v___x_561_, 0);
v_val_563_ = lean_ctor_get(v___x_561_, 1);
v___x_564_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_555_, v_key_562_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; 
v___x_565_ = lean_box(0);
return v___x_565_;
}
else
{
lean_object* v___x_566_; 
lean_inc(v_val_563_);
v___x_566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_566_, 0, v_val_563_);
return v___x_566_;
}
}
case 1:
{
lean_object* v_node_567_; size_t v___x_568_; size_t v___x_569_; 
v_node_567_ = lean_ctor_get(v___x_561_, 0);
v___x_568_ = ((size_t)5ULL);
v___x_569_ = lean_usize_shift_right(v_x_554_, v___x_568_);
v_x_553_ = v_node_567_;
v_x_554_ = v___x_569_;
goto _start;
}
default: 
{
lean_object* v___x_571_; 
v___x_571_ = lean_box(0);
return v___x_571_;
}
}
}
else
{
lean_object* v_ks_572_; lean_object* v_vs_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v_ks_572_ = lean_ctor_get(v_x_553_, 0);
v_vs_573_ = lean_ctor_get(v_x_553_, 1);
v___x_574_ = lean_unsigned_to_nat(0u);
v___x_575_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_572_, v_vs_573_, v___x_574_, v_x_555_);
return v___x_575_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_576_, lean_object* v_x_577_, lean_object* v_x_578_){
_start:
{
size_t v_x_391__boxed_579_; lean_object* v_res_580_; 
v_x_391__boxed_579_ = lean_unbox_usize(v_x_577_);
lean_dec(v_x_577_);
v_res_580_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_576_, v_x_391__boxed_579_, v_x_578_);
lean_dec_ref(v_x_578_);
lean_dec_ref(v_x_576_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(lean_object* v_x_581_, lean_object* v_x_582_){
_start:
{
uint64_t v___x_583_; size_t v___x_584_; lean_object* v___x_585_; 
v___x_583_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_582_);
v___x_584_ = lean_uint64_to_usize(v___x_583_);
v___x_585_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_581_, v___x_584_, v_x_582_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg___boxed(lean_object* v_x_586_, lean_object* v_x_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_586_, v_x_587_);
lean_dec_ref(v_x_587_);
lean_dec_ref(v_x_586_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(lean_object* v_s_589_, lean_object* v_lin_590_){
_start:
{
lean_object* v_ordered_591_; lean_object* v_index_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_612_; 
v_ordered_591_ = lean_ctor_get(v_s_589_, 0);
v_index_592_ = lean_ctor_get(v_s_589_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v_s_589_);
if (v_isSharedCheck_612_ == 0)
{
v___x_594_ = v_s_589_;
v_isShared_595_ = v_isSharedCheck_612_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_index_592_);
lean_inc(v_ordered_591_);
lean_dec(v_s_589_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_612_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v___x_596_; 
v___x_596_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_592_, v_lin_590_);
lean_dec_ref(v_index_592_);
if (lean_obj_tag(v___x_596_) == 0)
{
lean_object* v___x_597_; 
lean_del_object(v___x_594_);
lean_dec(v_ordered_591_);
v___x_597_ = lean_box(0);
return v___x_597_;
}
else
{
lean_object* v_val_598_; lean_object* v___x_599_; 
v_val_598_ = lean_ctor_get(v___x_596_, 0);
lean_inc(v_val_598_);
lean_dec_ref_known(v___x_596_, 1);
v___x_599_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_ordered_591_, v_val_598_);
lean_dec(v_ordered_591_);
if (lean_obj_tag(v___x_599_) == 0)
{
lean_object* v___x_600_; 
lean_dec(v_val_598_);
lean_del_object(v___x_594_);
v___x_600_ = lean_box(0);
return v___x_600_;
}
else
{
lean_object* v_val_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_611_; 
v_val_601_ = lean_ctor_get(v___x_599_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_599_);
if (v_isSharedCheck_611_ == 0)
{
v___x_603_ = v___x_599_;
v_isShared_604_ = v_isSharedCheck_611_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_val_601_);
lean_dec(v___x_599_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_611_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_606_; 
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 1, v_val_601_);
lean_ctor_set(v___x_594_, 0, v_val_598_);
v___x_606_ = v___x_594_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_val_598_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_val_601_);
v___x_606_ = v_reuseFailAlloc_610_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
lean_object* v___x_608_; 
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v___x_606_);
v___x_608_ = v___x_603_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v___x_606_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
return v___x_608_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f___boxed(lean_object* v_s_613_, lean_object* v_lin_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_s_613_, v_lin_614_);
lean_dec_ref(v_lin_614_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(lean_object* v_00_u03b2_616_, lean_object* v_x_617_, lean_object* v_x_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_x_617_, v_x_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_620_, lean_object* v_x_621_, lean_object* v_x_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0(v_00_u03b2_620_, v_x_621_, v_x_622_);
lean_dec_ref(v_x_622_);
lean_dec_ref(v_x_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(lean_object* v_00_u03b4_624_, lean_object* v_t_625_, lean_object* v_k_626_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___redArg(v_t_625_, v_k_626_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1___boxed(lean_object* v_00_u03b4_628_, lean_object* v_t_629_, lean_object* v_k_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__1(v_00_u03b4_628_, v_t_629_, v_k_630_);
lean_dec(v_k_630_);
lean_dec(v_t_629_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_632_, lean_object* v_x_633_, size_t v_x_634_, lean_object* v_x_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___redArg(v_x_633_, v_x_634_, v_x_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_637_, lean_object* v_x_638_, lean_object* v_x_639_, lean_object* v_x_640_){
_start:
{
size_t v_x_500__boxed_641_; lean_object* v_res_642_; 
v_x_500__boxed_641_ = lean_unbox_usize(v_x_639_);
lean_dec(v_x_639_);
v_res_642_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0(v_00_u03b2_637_, v_x_638_, v_x_500__boxed_641_, v_x_640_);
lean_dec_ref(v_x_640_);
lean_dec_ref(v_x_638_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_643_, lean_object* v_keys_644_, lean_object* v_vals_645_, lean_object* v_heq_646_, lean_object* v_i_647_, lean_object* v_k_648_){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_644_, v_vals_645_, v_i_647_, v_k_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_650_, lean_object* v_keys_651_, lean_object* v_vals_652_, lean_object* v_heq_653_, lean_object* v_i_654_, lean_object* v_k_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_650_, v_keys_651_, v_vals_652_, v_heq_653_, v_i_654_, v_k_655_);
lean_dec_ref(v_k_655_);
lean_dec_ref(v_vals_652_);
lean_dec_ref(v_keys_651_);
return v_res_656_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(lean_object* v_00_u03b1_663_){
_start:
{
lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_665_ = l_Lean_Expr_isConstOf(v_00_u03b1_663_, v___x_664_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__3));
v___x_667_ = l_Lean_Expr_isConstOf(v_00_u03b1_663_, v___x_666_);
return v___x_667_;
}
else
{
return v___x_665_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___boxed(lean_object* v_00_u03b1_668_){
_start:
{
uint8_t v_res_669_; lean_object* v_r_670_; 
v_res_669_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_00_u03b1_668_);
lean_dec_ref(v_00_u03b1_668_);
v_r_670_ = lean_box(v_res_669_);
return v_r_670_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom(lean_object* v_e_679_){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; uint8_t v___x_682_; 
v___x_680_ = l_Lean_bootstrapRelationExpr(v_e_679_);
v___x_681_ = l_Lean_Expr_cleanupAnnotations(v___x_680_);
lean_dec_ref(v___x_680_);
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
v_r_700_ = lean_box(v_res_699_);
return v_r_700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(lean_object* v_e_701_, lean_object* v_a_702_){
_start:
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = l_Lean_bootstrapRelationExpr(v_e_701_);
v___x_708_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___x_707_, v_a_702_);
if (lean_obj_tag(v___x_708_) == 0)
{
lean_object* v_a_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_782_; 
v_a_709_ = lean_ctor_get(v___x_708_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_708_);
if (v_isSharedCheck_782_ == 0)
{
v___x_711_ = v___x_708_;
v_isShared_712_ = v_isSharedCheck_782_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_a_709_);
lean_dec(v___x_708_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_782_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___x_713_; uint8_t v___x_714_; 
v___x_713_ = l_Lean_Expr_cleanupAnnotations(v_a_709_);
lean_dec(v_a_709_);
v___x_714_ = l_Lean_Expr_isApp(v___x_713_);
if (v___x_714_ == 0)
{
lean_dec_ref(v___x_713_);
lean_del_object(v___x_711_);
goto v___jp_704_;
}
else
{
lean_object* v___x_715_; uint8_t v___x_716_; 
v___x_715_ = l_Lean_Expr_appFnCleanup___redArg(v___x_713_);
v___x_716_ = l_Lean_Expr_isApp(v___x_715_);
if (v___x_716_ == 0)
{
lean_dec_ref(v___x_715_);
lean_dec_ref(v___x_713_);
lean_del_object(v___x_711_);
goto v___jp_704_;
}
else
{
lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_717_ = l_Lean_Expr_appFnCleanup___redArg(v___x_715_);
v___x_718_ = l_Lean_Expr_isApp(v___x_717_);
if (v___x_718_ == 0)
{
lean_dec_ref(v___x_717_);
lean_dec_ref(v___x_715_);
lean_dec_ref(v___x_713_);
lean_del_object(v___x_711_);
goto v___jp_704_;
}
else
{
lean_object* v_arg_719_; lean_object* v_arg_720_; lean_object* v_arg_721_; lean_object* v___x_722_; lean_object* v___x_723_; uint8_t v___x_724_; 
v_arg_719_ = lean_ctor_get(v___x_713_, 1);
lean_inc_ref(v_arg_719_);
lean_dec_ref(v___x_713_);
v_arg_720_ = lean_ctor_get(v___x_715_, 1);
lean_inc_ref(v_arg_720_);
lean_dec_ref(v___x_715_);
v_arg_721_ = lean_ctor_get(v___x_717_, 1);
lean_inc_ref(v_arg_721_);
v___x_722_ = l_Lean_Expr_appFnCleanup___redArg(v___x_717_);
lean_dec_ref(v___x_717_);
v___x_723_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__1));
v___x_724_ = l_Lean_Expr_isConstOf(v___x_722_, v___x_723_);
if (v___x_724_ == 0)
{
uint8_t v___x_725_; 
v___x_725_ = l_Lean_Expr_isApp(v___x_722_);
if (v___x_725_ == 0)
{
lean_dec_ref(v___x_722_);
lean_dec_ref(v_arg_721_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_del_object(v___x_711_);
goto v___jp_704_;
}
else
{
lean_object* v___x_726_; lean_object* v___x_727_; uint8_t v___x_728_; 
v___x_726_ = l_Lean_Expr_appFnCleanup___redArg(v___x_722_);
v___x_727_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isArithAtom___closed__4));
v___x_728_ = l_Lean_Expr_isConstOf(v___x_726_, v___x_727_);
lean_dec_ref(v___x_726_);
if (v___x_728_ == 0)
{
lean_dec_ref(v___x_722_);
lean_dec_ref(v_arg_721_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_del_object(v___x_711_);
goto v___jp_704_;
}
else
{
lean_object* v_arg_729_; uint8_t v___x_730_; 
v_arg_729_ = lean_ctor_get(v___x_722_, 1);
lean_inc_ref(v_arg_729_);
lean_dec_ref(v___x_722_);
v___x_730_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; lean_object* v___x_733_; 
lean_dec_ref(v_arg_729_);
lean_dec_ref(v_arg_721_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
v___x_731_ = lean_box(0);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_731_);
v___x_733_ = v___x_711_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v___x_731_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
return v___x_733_;
}
}
else
{
lean_object* v___x_735_; uint8_t v___x_736_; uint8_t v_____do__lift_738_; 
v___x_735_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_736_ = l_Lean_Expr_isConstOf(v_arg_729_, v___x_735_);
lean_dec_ref(v_arg_729_);
if (v___x_736_ == 0)
{
lean_object* v___x_748_; 
v___x_748_ = l_Lean_Meta_Structural_isInstLEInt___redArg(v_arg_721_, v_a_702_);
if (lean_obj_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; uint8_t v___x_750_; 
v_a_749_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_a_749_);
lean_dec_ref_known(v___x_748_, 1);
v___x_750_ = lean_unbox(v_a_749_);
lean_dec(v_a_749_);
v_____do__lift_738_ = v___x_750_;
goto v___jp_737_;
}
else
{
lean_object* v_a_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_758_; 
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_del_object(v___x_711_);
v_a_751_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_758_ == 0)
{
v___x_753_ = v___x_748_;
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_a_751_);
lean_dec(v___x_748_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_756_; 
if (v_isShared_754_ == 0)
{
v___x_756_ = v___x_753_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_751_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
else
{
lean_object* v___x_759_; 
v___x_759_ = l_Lean_Meta_Structural_isInstLENat___redArg(v_arg_721_, v_a_702_);
if (lean_obj_tag(v___x_759_) == 0)
{
lean_object* v_a_760_; uint8_t v___x_761_; 
v_a_760_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_760_);
lean_dec_ref_known(v___x_759_, 1);
v___x_761_ = lean_unbox(v_a_760_);
lean_dec(v_a_760_);
v_____do__lift_738_ = v___x_761_;
goto v___jp_737_;
}
else
{
lean_object* v_a_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_769_; 
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
lean_del_object(v___x_711_);
v_a_762_ = lean_ctor_get(v___x_759_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_759_);
if (v_isSharedCheck_769_ == 0)
{
v___x_764_ = v___x_759_;
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_a_762_);
lean_dec(v___x_759_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_767_; 
if (v_isShared_765_ == 0)
{
v___x_767_ = v___x_764_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_a_762_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
}
v___jp_737_:
{
if (v_____do__lift_738_ == 0)
{
lean_object* v___x_739_; lean_object* v___x_741_; 
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
v___x_739_ = lean_box(0);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_739_);
v___x_741_ = v___x_711_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_739_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
else
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_743_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_743_, 0, v_arg_720_);
lean_ctor_set(v___x_743_, 1, v_arg_719_);
lean_ctor_set_uint8(v___x_743_, sizeof(void*)*2, v___x_724_);
lean_ctor_set_uint8(v___x_743_, sizeof(void*)*2 + 1, v___x_736_);
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_744_);
v___x_746_ = v___x_711_;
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
}
}
}
}
}
else
{
uint8_t v___x_770_; 
lean_dec_ref(v___x_722_);
v___x_770_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt(v_arg_721_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; lean_object* v___x_773_; 
lean_dec_ref(v_arg_721_);
lean_dec_ref(v_arg_720_);
lean_dec_ref(v_arg_719_);
v___x_771_ = lean_box(0);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_771_);
v___x_773_ = v___x_711_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_771_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
else
{
lean_object* v___x_775_; uint8_t v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_775_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_isNatOrInt___closed__1));
v___x_776_ = l_Lean_Expr_isConstOf(v_arg_721_, v___x_775_);
lean_dec_ref(v_arg_721_);
v___x_777_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_777_, 0, v_arg_720_);
lean_ctor_set(v___x_777_, 1, v_arg_719_);
lean_ctor_set_uint8(v___x_777_, sizeof(void*)*2, v___x_724_);
lean_ctor_set_uint8(v___x_777_, sizeof(void*)*2 + 1, v___x_776_);
v___x_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_778_);
v___x_780_ = v___x_711_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v___x_778_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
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
lean_object* v_a_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_790_; 
v_a_783_ = lean_ctor_get(v___x_708_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v___x_708_);
if (v_isSharedCheck_790_ == 0)
{
v___x_785_ = v___x_708_;
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_a_783_);
lean_dec(v___x_708_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_790_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_788_; 
if (v_isShared_786_ == 0)
{
v___x_788_ = v___x_785_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_a_783_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg___boxed(lean_object* v_e_791_, lean_object* v_a_792_, lean_object* v_a_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_791_, v_a_792_);
lean_dec(v_a_792_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(lean_object* v_e_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
lean_object* v___x_801_; 
v___x_801_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_795_, v_a_797_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___boxed(lean_object* v_e_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f(v_e_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_);
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry_spec__0(lean_object* v_a_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = lean_nat_to_int(v_a_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(lean_object* v_p_811_, lean_object* v_atom_812_, lean_object* v_entries_813_){
_start:
{
lean_object* v_k_814_; lean_object* v___x_815_; lean_object* v_lin_816_; lean_object* v___y_818_; 
v_k_814_ = l_Int_Internal_Linear_Poly_getConst(v_p_811_);
v___x_815_ = lean_int_neg(v_k_814_);
v_lin_816_ = l_Int_Internal_Linear_Poly_addConst(v_p_811_, v___x_815_);
lean_dec(v___x_815_);
if (lean_obj_tag(v_lin_816_) == 0)
{
lean_dec_ref_known(v_lin_816_, 1);
lean_dec(v_k_814_);
lean_dec_ref(v_atom_812_);
return v_entries_813_;
}
else
{
lean_object* v_ordered_822_; 
v_ordered_822_ = lean_ctor_get(v_entries_813_, 0);
if (lean_obj_tag(v_ordered_822_) == 0)
{
lean_object* v_size_823_; 
v_size_823_ = lean_ctor_get(v_ordered_822_, 0);
lean_inc(v_size_823_);
v___y_818_ = v_size_823_;
goto v___jp_817_;
}
else
{
lean_object* v___x_824_; 
v___x_824_ = lean_unsigned_to_nat(0u);
v___y_818_ = v___x_824_;
goto v___jp_817_;
}
}
v___jp_817_:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_819_ = lean_nat_to_int(v___y_818_);
v___x_820_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_820_, 0, v_lin_816_);
lean_ctor_set(v___x_820_, 1, v_k_814_);
lean_ctor_set(v___x_820_, 2, v_atom_812_);
v___x_821_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_entries_813_, v___x_819_, v___x_820_);
return v___x_821_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0(void){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_825_ = lean_unsigned_to_nat(1u);
v___x_826_ = lean_nat_to_int(v___x_825_);
return v___x_826_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1(void){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_828_ = lean_int_neg(v___x_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(lean_object* v_gen_840_, lean_object* v_c_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_c_841_, v_a_849_);
if (lean_obj_tag(v___x_853_) == 0)
{
lean_object* v_a_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_965_; 
v_a_854_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_965_ == 0)
{
v___x_856_ = v___x_853_;
v_isShared_857_ = v_isSharedCheck_965_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_a_854_);
lean_dec(v___x_853_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_965_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
if (lean_obj_tag(v_a_854_) == 1)
{
lean_object* v_val_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_960_; 
lean_del_object(v___x_856_);
v_val_858_ = lean_ctor_get(v_a_854_, 0);
v_isSharedCheck_960_ = !lean_is_exclusive(v_a_854_);
if (v_isSharedCheck_960_ == 0)
{
v___x_860_ = v_a_854_;
v_isShared_861_ = v_isSharedCheck_960_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_val_858_);
lean_dec(v_a_854_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_960_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v_a_862_; lean_object* v_b_863_; uint8_t v_isEq_864_; uint8_t v_isNat_865_; lean_object* v_fst_867_; lean_object* v_fst_868_; lean_object* v_snd_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; 
v_a_862_ = lean_ctor_get(v_val_858_, 0);
lean_inc_ref(v_a_862_);
v_b_863_ = lean_ctor_get(v_val_858_, 1);
lean_inc_ref(v_b_863_);
v_isEq_864_ = lean_ctor_get_uint8(v_val_858_, sizeof(void*)*2);
v_isNat_865_ = lean_ctor_get_uint8(v_val_858_, sizeof(void*)*2 + 1);
lean_dec(v_val_858_);
if (v_isNat_865_ == 0)
{
lean_object* v___x_925_; 
lean_del_object(v___x_860_);
v___x_925_ = lean_box(0);
v_fst_867_ = v_a_862_;
v_fst_868_ = v_b_863_;
v_snd_869_ = v___x_925_;
v___y_870_ = v_a_842_;
v___y_871_ = v_a_843_;
v___y_872_ = v_a_844_;
v___y_873_ = v_a_845_;
v___y_874_ = v_a_846_;
v___y_875_ = v_a_847_;
v___y_876_ = v_a_848_;
v___y_877_ = v_a_849_;
v___y_878_ = v_a_850_;
v___y_879_ = v_a_851_;
goto v___jp_866_;
}
else
{
lean_object* v___x_926_; 
lean_inc_ref(v_a_862_);
v___x_926_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_a_862_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
if (lean_obj_tag(v___x_926_) == 0)
{
lean_object* v_a_927_; lean_object* v_fst_928_; lean_object* v_snd_929_; lean_object* v___x_930_; 
v_a_927_ = lean_ctor_get(v___x_926_, 0);
lean_inc(v_a_927_);
lean_dec_ref_known(v___x_926_, 1);
v_fst_928_ = lean_ctor_get(v_a_927_, 0);
lean_inc(v_fst_928_);
v_snd_929_ = lean_ctor_get(v_a_927_, 1);
lean_inc(v_snd_929_);
lean_dec(v_a_927_);
lean_inc_ref(v_b_863_);
v___x_930_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_b_863_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
if (lean_obj_tag(v___x_930_) == 0)
{
lean_object* v_a_931_; lean_object* v_fst_932_; lean_object* v_snd_933_; lean_object* v___y_935_; 
v_a_931_ = lean_ctor_get(v___x_930_, 0);
lean_inc(v_a_931_);
lean_dec_ref_known(v___x_930_, 1);
v_fst_932_ = lean_ctor_get(v_a_931_, 0);
lean_inc(v_fst_932_);
v_snd_933_ = lean_ctor_get(v_a_931_, 1);
lean_inc(v_snd_933_);
lean_dec(v_a_931_);
if (v_isEq_864_ == 0)
{
lean_object* v___x_942_; 
v___x_942_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__4));
v___y_935_ = v___x_942_;
goto v___jp_934_;
}
else
{
lean_object* v___x_943_; 
v___x_943_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__6));
v___y_935_ = v___x_943_;
goto v___jp_934_;
}
v___jp_934_:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_940_; 
v___x_936_ = lean_box(0);
lean_inc(v___y_935_);
v___x_937_ = l_Lean_mkConst(v___y_935_, v___x_936_);
lean_inc(v_fst_932_);
lean_inc(v_fst_928_);
v___x_938_ = l_Lean_mkApp6(v___x_937_, v_a_862_, v_b_863_, v_fst_928_, v_fst_932_, v_snd_929_, v_snd_933_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_938_);
v___x_940_ = v___x_860_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v___x_938_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
v_fst_867_ = v_fst_928_;
v_fst_868_ = v_fst_932_;
v_snd_869_ = v___x_940_;
v___y_870_ = v_a_842_;
v___y_871_ = v_a_843_;
v___y_872_ = v_a_844_;
v___y_873_ = v_a_845_;
v___y_874_ = v_a_846_;
v___y_875_ = v_a_847_;
v___y_876_ = v_a_848_;
v___y_877_ = v_a_849_;
v___y_878_ = v_a_850_;
v___y_879_ = v_a_851_;
goto v___jp_866_;
}
}
}
else
{
lean_object* v_a_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_951_; 
lean_dec(v_snd_929_);
lean_dec(v_fst_928_);
lean_dec_ref(v_b_863_);
lean_dec_ref(v_a_862_);
lean_del_object(v___x_860_);
lean_dec(v_gen_840_);
v_a_944_ = lean_ctor_get(v___x_930_, 0);
v_isSharedCheck_951_ = !lean_is_exclusive(v___x_930_);
if (v_isSharedCheck_951_ == 0)
{
v___x_946_ = v___x_930_;
v_isShared_947_ = v_isSharedCheck_951_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_a_944_);
lean_dec(v___x_930_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_951_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
lean_object* v___x_949_; 
if (v_isShared_947_ == 0)
{
v___x_949_ = v___x_946_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v_a_944_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
}
}
else
{
lean_object* v_a_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_959_; 
lean_dec_ref(v_b_863_);
lean_dec_ref(v_a_862_);
lean_del_object(v___x_860_);
lean_dec(v_gen_840_);
v_a_952_ = lean_ctor_get(v___x_926_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_926_);
if (v_isSharedCheck_959_ == 0)
{
v___x_954_ = v___x_926_;
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_a_952_);
lean_dec(v___x_926_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_957_; 
if (v_isShared_955_ == 0)
{
v___x_957_ = v___x_954_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_a_952_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
v___jp_866_:
{
lean_object* v___x_880_; 
lean_inc(v_gen_840_);
v___x_880_ = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_867_, v_gen_840_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
if (lean_obj_tag(v___x_880_) == 0)
{
lean_object* v_a_881_; lean_object* v___x_882_; 
v_a_881_ = lean_ctor_get(v___x_880_, 0);
lean_inc(v_a_881_);
lean_dec_ref_known(v___x_880_, 1);
v___x_882_ = l_Lean_Meta_Grind_Arith_Cutsat_toLinearExpr(v_fst_868_, v_gen_840_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
if (lean_obj_tag(v___x_882_) == 0)
{
lean_object* v_a_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_908_; 
v_a_883_ = lean_ctor_get(v___x_882_, 0);
v_isSharedCheck_908_ = !lean_is_exclusive(v___x_882_);
if (v_isSharedCheck_908_ == 0)
{
v___x_885_ = v___x_882_;
v_isShared_886_ = v_isSharedCheck_908_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_a_883_);
lean_dec(v___x_882_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_908_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_888_; 
lean_inc(v_a_883_);
lean_inc(v_a_881_);
v___x_887_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_887_, 0, v_a_881_);
lean_ctor_set(v___x_887_, 1, v_a_883_);
v___x_888_ = l_Int_Internal_Linear_Expr_norm(v___x_887_);
lean_dec_ref_known(v___x_887_, 2);
if (v_isEq_864_ == 0)
{
uint8_t v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_894_; 
v___x_889_ = 0;
v___x_890_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_890_, 0, v_snd_869_);
lean_ctor_set(v___x_890_, 1, v_a_881_);
lean_ctor_set(v___x_890_, 2, v_a_883_);
lean_ctor_set_uint8(v___x_890_, sizeof(void*)*3, v___x_889_);
v___x_891_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_892_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_888_, v___x_890_, v___x_891_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 0, v___x_892_);
v___x_894_ = v___x_885_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_892_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; lean_object* v___x_899_; uint8_t v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_896_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
lean_inc_ref(v___x_888_);
v___x_897_ = l_Int_Internal_Linear_Poly_mul(v___x_888_, v___x_896_);
v___x_898_ = 2;
lean_inc(v_a_883_);
lean_inc(v_a_881_);
lean_inc(v_snd_869_);
v___x_899_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_899_, 0, v_snd_869_);
lean_ctor_set(v___x_899_, 1, v_a_881_);
lean_ctor_set(v___x_899_, 2, v_a_883_);
lean_ctor_set_uint8(v___x_899_, sizeof(void*)*3, v___x_898_);
v___x_900_ = 1;
v___x_901_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_901_, 0, v_snd_869_);
lean_ctor_set(v___x_901_, 1, v_a_881_);
lean_ctor_set(v___x_901_, 2, v_a_883_);
lean_ctor_set_uint8(v___x_901_, sizeof(void*)*3, v___x_900_);
v___x_902_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_903_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_888_, v___x_901_, v___x_902_);
v___x_904_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_mkEntry(v___x_897_, v___x_899_, v___x_903_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 0, v___x_904_);
v___x_906_ = v___x_885_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_904_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
else
{
lean_object* v_a_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_916_; 
lean_dec(v_a_881_);
lean_dec(v_snd_869_);
v_a_909_ = lean_ctor_get(v___x_882_, 0);
v_isSharedCheck_916_ = !lean_is_exclusive(v___x_882_);
if (v_isSharedCheck_916_ == 0)
{
v___x_911_ = v___x_882_;
v_isShared_912_ = v_isSharedCheck_916_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_a_909_);
lean_dec(v___x_882_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_916_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_914_; 
if (v_isShared_912_ == 0)
{
v___x_914_ = v___x_911_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v_a_909_);
v___x_914_ = v_reuseFailAlloc_915_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
return v___x_914_;
}
}
}
}
else
{
lean_object* v_a_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_924_; 
lean_dec(v_snd_869_);
lean_dec_ref(v_fst_868_);
lean_dec(v_gen_840_);
v_a_917_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_924_ == 0)
{
v___x_919_ = v___x_880_;
v_isShared_920_ = v_isSharedCheck_924_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_a_917_);
lean_dec(v___x_880_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_924_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v___x_922_; 
if (v_isShared_920_ == 0)
{
v___x_922_ = v___x_919_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v_a_917_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
}
}
}
else
{
lean_object* v___x_961_; lean_object* v___x_963_; 
lean_dec(v_a_854_);
lean_dec(v_gen_840_);
v___x_961_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v___x_961_);
v___x_963_ = v___x_856_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v___x_961_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
return v___x_963_;
}
}
}
}
else
{
lean_object* v_a_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_973_; 
lean_dec(v_gen_840_);
v_a_966_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_973_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_973_ == 0)
{
v___x_968_ = v___x_853_;
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_a_966_);
lean_dec(v___x_853_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v___x_971_; 
if (v_isShared_969_ == 0)
{
v___x_971_ = v___x_968_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_a_966_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___boxed(lean_object* v_gen_974_, lean_object* v_c_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_gen_974_, v_c_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_);
lean_dec(v_a_985_);
lean_dec_ref(v_a_984_);
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_a_977_);
lean_dec(v_a_976_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(lean_object* v_b_988_, lean_object* v_k_989_, lean_object* v_t_990_){
_start:
{
if (lean_obj_tag(v_t_990_) == 0)
{
lean_object* v_size_991_; lean_object* v_k_992_; lean_object* v_v_993_; lean_object* v_l_994_; lean_object* v_r_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1018_; 
v_size_991_ = lean_ctor_get(v_t_990_, 0);
v_k_992_ = lean_ctor_get(v_t_990_, 1);
v_v_993_ = lean_ctor_get(v_t_990_, 2);
v_l_994_ = lean_ctor_get(v_t_990_, 3);
v_r_995_ = lean_ctor_get(v_t_990_, 4);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_t_990_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_997_ = v_t_990_;
v_isShared_998_ = v_isSharedCheck_1018_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_r_995_);
lean_inc(v_l_994_);
lean_inc(v_v_993_);
lean_inc(v_k_992_);
lean_inc(v_size_991_);
lean_dec(v_t_990_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1018_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
uint8_t v___x_999_; 
v___x_999_ = lean_int_dec_lt(v_k_989_, v_k_992_);
if (v___x_999_ == 0)
{
uint8_t v___x_1000_; 
v___x_1000_ = lean_int_dec_eq(v_k_989_, v_k_992_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; lean_object* v___x_1003_; 
v___x_1001_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_988_, v_k_989_, v_r_995_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 4, v___x_1001_);
v___x_1003_ = v___x_997_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_size_991_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_k_992_);
lean_ctor_set(v_reuseFailAlloc_1004_, 2, v_v_993_);
lean_ctor_set(v_reuseFailAlloc_1004_, 3, v_l_994_);
lean_ctor_set(v_reuseFailAlloc_1004_, 4, v___x_1001_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
else
{
lean_object* v_k_1005_; lean_object* v_k_1006_; uint8_t v___x_1007_; 
lean_dec(v_k_992_);
v_k_1005_ = lean_ctor_get(v_v_993_, 1);
v_k_1006_ = lean_ctor_get(v_b_988_, 1);
v___x_1007_ = lean_int_dec_lt(v_k_1005_, v_k_1006_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1009_; 
lean_dec_ref(v_b_988_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 1, v_k_989_);
v___x_1009_ = v___x_997_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_size_991_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v_k_989_);
lean_ctor_set(v_reuseFailAlloc_1010_, 2, v_v_993_);
lean_ctor_set(v_reuseFailAlloc_1010_, 3, v_l_994_);
lean_ctor_set(v_reuseFailAlloc_1010_, 4, v_r_995_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
else
{
lean_object* v___x_1012_; 
lean_dec(v_v_993_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 2, v_b_988_);
lean_ctor_set(v___x_997_, 1, v_k_989_);
v___x_1012_ = v___x_997_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_size_991_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v_k_989_);
lean_ctor_set(v_reuseFailAlloc_1013_, 2, v_b_988_);
lean_ctor_set(v_reuseFailAlloc_1013_, 3, v_l_994_);
lean_ctor_set(v_reuseFailAlloc_1013_, 4, v_r_995_);
v___x_1012_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
return v___x_1012_;
}
}
}
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1016_; 
v___x_1014_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_b_988_, v_k_989_, v_l_994_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 3, v___x_1014_);
v___x_1016_ = v___x_997_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_size_991_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v_k_992_);
lean_ctor_set(v_reuseFailAlloc_1017_, 2, v_v_993_);
lean_ctor_set(v_reuseFailAlloc_1017_, 3, v___x_1014_);
lean_ctor_set(v_reuseFailAlloc_1017_, 4, v_r_995_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
}
else
{
lean_dec(v_k_989_);
lean_dec_ref(v_b_988_);
return v_t_990_;
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = lean_nat_to_int(v___x_1019_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(lean_object* v_init_1021_, lean_object* v_x_1022_){
_start:
{
if (lean_obj_tag(v_x_1022_) == 0)
{
lean_object* v_v_1023_; lean_object* v_l_1024_; lean_object* v_r_1025_; lean_object* v___x_1026_; lean_object* v_ordered_1027_; lean_object* v_index_1028_; lean_object* v_lin_1029_; lean_object* v___x_1030_; 
v_v_1023_ = lean_ctor_get(v_x_1022_, 2);
lean_inc(v_v_1023_);
v_l_1024_ = lean_ctor_get(v_x_1022_, 3);
lean_inc(v_l_1024_);
v_r_1025_ = lean_ctor_get(v_x_1022_, 4);
lean_inc(v_r_1025_);
lean_dec_ref_known(v_x_1022_, 5);
v___x_1026_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1021_, v_l_1024_);
v_ordered_1027_ = lean_ctor_get(v___x_1026_, 0);
v_index_1028_ = lean_ctor_get(v___x_1026_, 1);
v_lin_1029_ = lean_ctor_get(v_v_1023_, 0);
v___x_1030_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f_spec__0___redArg(v_index_1028_, v_lin_1029_);
if (lean_obj_tag(v___x_1030_) == 1)
{
lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1040_; 
lean_inc_ref(v_index_1028_);
lean_inc(v_ordered_1027_);
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_1026_);
if (v_isSharedCheck_1040_ == 0)
{
lean_object* v_unused_1041_; lean_object* v_unused_1042_; 
v_unused_1041_ = lean_ctor_get(v___x_1026_, 1);
lean_dec(v_unused_1041_);
v_unused_1042_ = lean_ctor_get(v___x_1026_, 0);
lean_dec(v_unused_1042_);
v___x_1032_ = v___x_1026_;
v_isShared_1033_ = v_isSharedCheck_1040_;
goto v_resetjp_1031_;
}
else
{
lean_dec(v___x_1026_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1040_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v_val_1034_; lean_object* v___x_1035_; lean_object* v___x_1037_; 
v_val_1034_ = lean_ctor_get(v___x_1030_, 0);
lean_inc(v_val_1034_);
lean_dec_ref_known(v___x_1030_, 1);
v___x_1035_ = l_Std_DTreeMap_Internal_Impl_Const_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__1(v_v_1023_, v_val_1034_, v_ordered_1027_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 0, v___x_1035_);
v___x_1037_ = v___x_1032_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1035_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_index_1028_);
v___x_1037_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
v_init_1021_ = v___x_1037_;
v_x_1022_ = v_r_1025_;
goto _start;
}
}
}
else
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
lean_dec(v___x_1030_);
v___x_1043_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1044_ = l_Std_DTreeMap_Internal_Impl_maxKeyD___redArg(v_ordered_1027_, v___x_1043_);
v___x_1045_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v___x_1046_ = lean_int_add(v___x_1044_, v___x_1045_);
lean_dec(v___x_1044_);
v___x_1047_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1026_, v___x_1046_, v_v_1023_);
v_init_1021_ = v___x_1047_;
v_x_1022_ = v_r_1025_;
goto _start;
}
}
else
{
return v_init_1021_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(lean_object* v_k_1049_, lean_object* v_t_1050_){
_start:
{
if (lean_obj_tag(v_t_1050_) == 0)
{
lean_object* v_k_1051_; lean_object* v_v_1052_; lean_object* v_l_1053_; lean_object* v_r_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1709_; 
v_k_1051_ = lean_ctor_get(v_t_1050_, 1);
v_v_1052_ = lean_ctor_get(v_t_1050_, 2);
v_l_1053_ = lean_ctor_get(v_t_1050_, 3);
v_r_1054_ = lean_ctor_get(v_t_1050_, 4);
v_isSharedCheck_1709_ = !lean_is_exclusive(v_t_1050_);
if (v_isSharedCheck_1709_ == 0)
{
lean_object* v_unused_1710_; 
v_unused_1710_ = lean_ctor_get(v_t_1050_, 0);
lean_dec(v_unused_1710_);
v___x_1056_ = v_t_1050_;
v_isShared_1057_ = v_isSharedCheck_1709_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_r_1054_);
lean_inc(v_l_1053_);
lean_inc(v_v_1052_);
lean_inc(v_k_1051_);
lean_dec(v_t_1050_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1709_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
uint8_t v___x_1058_; 
v___x_1058_ = lean_int_dec_lt(v_k_1049_, v_k_1051_);
if (v___x_1058_ == 0)
{
uint8_t v___x_1059_; 
v___x_1059_ = lean_int_dec_eq(v_k_1049_, v_k_1051_);
if (v___x_1059_ == 0)
{
lean_object* v_impl_1060_; lean_object* v___x_1061_; 
v_impl_1060_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1049_, v_r_1054_);
v___x_1061_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1060_) == 0)
{
if (lean_obj_tag(v_l_1053_) == 0)
{
lean_object* v_size_1062_; lean_object* v_size_1063_; lean_object* v_k_1064_; lean_object* v_v_1065_; lean_object* v_l_1066_; lean_object* v_r_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v_size_1062_ = lean_ctor_get(v_impl_1060_, 0);
v_size_1063_ = lean_ctor_get(v_l_1053_, 0);
v_k_1064_ = lean_ctor_get(v_l_1053_, 1);
v_v_1065_ = lean_ctor_get(v_l_1053_, 2);
v_l_1066_ = lean_ctor_get(v_l_1053_, 3);
v_r_1067_ = lean_ctor_get(v_l_1053_, 4);
lean_inc(v_r_1067_);
v___x_1068_ = lean_unsigned_to_nat(3u);
v___x_1069_ = lean_nat_mul(v___x_1068_, v_size_1062_);
v___x_1070_ = lean_nat_dec_lt(v___x_1069_, v_size_1063_);
lean_dec(v___x_1069_);
if (v___x_1070_ == 0)
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1074_; 
lean_dec(v_r_1067_);
v___x_1071_ = lean_nat_add(v___x_1061_, v_size_1063_);
v___x_1072_ = lean_nat_add(v___x_1071_, v_size_1062_);
lean_dec(v___x_1071_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_impl_1060_);
lean_ctor_set(v___x_1056_, 0, v___x_1072_);
v___x_1074_ = v___x_1056_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v___x_1072_);
lean_ctor_set(v_reuseFailAlloc_1075_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1075_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1075_, 3, v_l_1053_);
lean_ctor_set(v_reuseFailAlloc_1075_, 4, v_impl_1060_);
v___x_1074_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
return v___x_1074_;
}
}
else
{
lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1141_; 
lean_inc(v_l_1066_);
lean_inc(v_v_1065_);
lean_inc(v_k_1064_);
lean_inc(v_size_1063_);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1141_ == 0)
{
lean_object* v_unused_1142_; lean_object* v_unused_1143_; lean_object* v_unused_1144_; lean_object* v_unused_1145_; lean_object* v_unused_1146_; 
v_unused_1142_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1142_);
v_unused_1143_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1143_);
v_unused_1144_ = lean_ctor_get(v_l_1053_, 2);
lean_dec(v_unused_1144_);
v_unused_1145_ = lean_ctor_get(v_l_1053_, 1);
lean_dec(v_unused_1145_);
v_unused_1146_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1146_);
v___x_1077_ = v_l_1053_;
v_isShared_1078_ = v_isSharedCheck_1141_;
goto v_resetjp_1076_;
}
else
{
lean_dec(v_l_1053_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1141_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v_size_1079_; lean_object* v_size_1080_; lean_object* v_k_1081_; lean_object* v_v_1082_; lean_object* v_l_1083_; lean_object* v_r_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; uint8_t v___x_1087_; 
v_size_1079_ = lean_ctor_get(v_l_1066_, 0);
v_size_1080_ = lean_ctor_get(v_r_1067_, 0);
v_k_1081_ = lean_ctor_get(v_r_1067_, 1);
v_v_1082_ = lean_ctor_get(v_r_1067_, 2);
v_l_1083_ = lean_ctor_get(v_r_1067_, 3);
v_r_1084_ = lean_ctor_get(v_r_1067_, 4);
v___x_1085_ = lean_unsigned_to_nat(2u);
v___x_1086_ = lean_nat_mul(v___x_1085_, v_size_1079_);
v___x_1087_ = lean_nat_dec_lt(v_size_1080_, v___x_1086_);
lean_dec(v___x_1086_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1116_; 
lean_inc(v_r_1084_);
lean_inc(v_l_1083_);
lean_inc(v_v_1082_);
lean_inc(v_k_1081_);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_r_1067_);
if (v_isSharedCheck_1116_ == 0)
{
lean_object* v_unused_1117_; lean_object* v_unused_1118_; lean_object* v_unused_1119_; lean_object* v_unused_1120_; lean_object* v_unused_1121_; 
v_unused_1117_ = lean_ctor_get(v_r_1067_, 4);
lean_dec(v_unused_1117_);
v_unused_1118_ = lean_ctor_get(v_r_1067_, 3);
lean_dec(v_unused_1118_);
v_unused_1119_ = lean_ctor_get(v_r_1067_, 2);
lean_dec(v_unused_1119_);
v_unused_1120_ = lean_ctor_get(v_r_1067_, 1);
lean_dec(v_unused_1120_);
v_unused_1121_ = lean_ctor_get(v_r_1067_, 0);
lean_dec(v_unused_1121_);
v___x_1089_ = v_r_1067_;
v_isShared_1090_ = v_isSharedCheck_1116_;
goto v_resetjp_1088_;
}
else
{
lean_dec(v_r_1067_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1116_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___x_1104_; lean_object* v___y_1106_; 
v___x_1091_ = lean_nat_add(v___x_1061_, v_size_1063_);
lean_dec(v_size_1063_);
v___x_1092_ = lean_nat_add(v___x_1091_, v_size_1062_);
lean_dec(v___x_1091_);
v___x_1104_ = lean_nat_add(v___x_1061_, v_size_1079_);
if (lean_obj_tag(v_l_1083_) == 0)
{
lean_object* v_size_1114_; 
v_size_1114_ = lean_ctor_get(v_l_1083_, 0);
lean_inc(v_size_1114_);
v___y_1106_ = v_size_1114_;
goto v___jp_1105_;
}
else
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_unsigned_to_nat(0u);
v___y_1106_ = v___x_1115_;
goto v___jp_1105_;
}
v___jp_1093_:
{
lean_object* v___x_1097_; lean_object* v___x_1099_; 
v___x_1097_ = lean_nat_add(v___y_1094_, v___y_1096_);
lean_dec(v___y_1096_);
lean_dec(v___y_1094_);
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 4, v_impl_1060_);
lean_ctor_set(v___x_1089_, 3, v_r_1084_);
lean_ctor_set(v___x_1089_, 2, v_v_1052_);
lean_ctor_set(v___x_1089_, 1, v_k_1051_);
lean_ctor_set(v___x_1089_, 0, v___x_1097_);
v___x_1099_ = v___x_1089_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1097_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1103_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1103_, 3, v_r_1084_);
lean_ctor_set(v_reuseFailAlloc_1103_, 4, v_impl_1060_);
v___x_1099_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
lean_object* v___x_1101_; 
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 4, v___x_1099_);
lean_ctor_set(v___x_1077_, 3, v___y_1095_);
lean_ctor_set(v___x_1077_, 2, v_v_1082_);
lean_ctor_set(v___x_1077_, 1, v_k_1081_);
lean_ctor_set(v___x_1077_, 0, v___x_1092_);
v___x_1101_ = v___x_1077_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1092_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_k_1081_);
lean_ctor_set(v_reuseFailAlloc_1102_, 2, v_v_1082_);
lean_ctor_set(v_reuseFailAlloc_1102_, 3, v___y_1095_);
lean_ctor_set(v_reuseFailAlloc_1102_, 4, v___x_1099_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
v___jp_1105_:
{
lean_object* v___x_1107_; lean_object* v___x_1109_; 
v___x_1107_ = lean_nat_add(v___x_1104_, v___y_1106_);
lean_dec(v___y_1106_);
lean_dec(v___x_1104_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_l_1083_);
lean_ctor_set(v___x_1056_, 3, v_l_1066_);
lean_ctor_set(v___x_1056_, 2, v_v_1065_);
lean_ctor_set(v___x_1056_, 1, v_k_1064_);
lean_ctor_set(v___x_1056_, 0, v___x_1107_);
v___x_1109_ = v___x_1056_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1113_, 1, v_k_1064_);
lean_ctor_set(v_reuseFailAlloc_1113_, 2, v_v_1065_);
lean_ctor_set(v_reuseFailAlloc_1113_, 3, v_l_1066_);
lean_ctor_set(v_reuseFailAlloc_1113_, 4, v_l_1083_);
v___x_1109_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_nat_add(v___x_1061_, v_size_1062_);
if (lean_obj_tag(v_r_1084_) == 0)
{
lean_object* v_size_1111_; 
v_size_1111_ = lean_ctor_get(v_r_1084_, 0);
lean_inc(v_size_1111_);
v___y_1094_ = v___x_1110_;
v___y_1095_ = v___x_1109_;
v___y_1096_ = v_size_1111_;
goto v___jp_1093_;
}
else
{
lean_object* v___x_1112_; 
v___x_1112_ = lean_unsigned_to_nat(0u);
v___y_1094_ = v___x_1110_;
v___y_1095_ = v___x_1109_;
v___y_1096_ = v___x_1112_;
goto v___jp_1093_;
}
}
}
}
}
else
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1127_; 
lean_del_object(v___x_1056_);
v___x_1122_ = lean_nat_add(v___x_1061_, v_size_1063_);
lean_dec(v_size_1063_);
v___x_1123_ = lean_nat_add(v___x_1122_, v_size_1062_);
lean_dec(v___x_1122_);
v___x_1124_ = lean_nat_add(v___x_1061_, v_size_1062_);
v___x_1125_ = lean_nat_add(v___x_1124_, v_size_1080_);
lean_dec(v___x_1124_);
lean_inc_ref(v_impl_1060_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 4, v_impl_1060_);
lean_ctor_set(v___x_1077_, 3, v_r_1067_);
lean_ctor_set(v___x_1077_, 2, v_v_1052_);
lean_ctor_set(v___x_1077_, 1, v_k_1051_);
lean_ctor_set(v___x_1077_, 0, v___x_1125_);
v___x_1127_ = v___x_1077_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v___x_1125_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1140_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1140_, 3, v_r_1067_);
lean_ctor_set(v_reuseFailAlloc_1140_, 4, v_impl_1060_);
v___x_1127_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1134_; 
v_isSharedCheck_1134_ = !lean_is_exclusive(v_impl_1060_);
if (v_isSharedCheck_1134_ == 0)
{
lean_object* v_unused_1135_; lean_object* v_unused_1136_; lean_object* v_unused_1137_; lean_object* v_unused_1138_; lean_object* v_unused_1139_; 
v_unused_1135_ = lean_ctor_get(v_impl_1060_, 4);
lean_dec(v_unused_1135_);
v_unused_1136_ = lean_ctor_get(v_impl_1060_, 3);
lean_dec(v_unused_1136_);
v_unused_1137_ = lean_ctor_get(v_impl_1060_, 2);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_impl_1060_, 1);
lean_dec(v_unused_1138_);
v_unused_1139_ = lean_ctor_get(v_impl_1060_, 0);
lean_dec(v_unused_1139_);
v___x_1129_ = v_impl_1060_;
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
else
{
lean_dec(v_impl_1060_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1132_; 
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 4, v___x_1127_);
lean_ctor_set(v___x_1129_, 3, v_l_1066_);
lean_ctor_set(v___x_1129_, 2, v_v_1065_);
lean_ctor_set(v___x_1129_, 1, v_k_1064_);
lean_ctor_set(v___x_1129_, 0, v___x_1123_);
v___x_1132_ = v___x_1129_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_k_1064_);
lean_ctor_set(v_reuseFailAlloc_1133_, 2, v_v_1065_);
lean_ctor_set(v_reuseFailAlloc_1133_, 3, v_l_1066_);
lean_ctor_set(v_reuseFailAlloc_1133_, 4, v___x_1127_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1147_; lean_object* v___x_1148_; lean_object* v___x_1150_; 
v_size_1147_ = lean_ctor_get(v_impl_1060_, 0);
v___x_1148_ = lean_nat_add(v___x_1061_, v_size_1147_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_impl_1060_);
lean_ctor_set(v___x_1056_, 0, v___x_1148_);
v___x_1150_ = v___x_1056_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1148_);
lean_ctor_set(v_reuseFailAlloc_1151_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1151_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1151_, 3, v_l_1053_);
lean_ctor_set(v_reuseFailAlloc_1151_, 4, v_impl_1060_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
else
{
if (lean_obj_tag(v_l_1053_) == 0)
{
lean_object* v_l_1152_; 
v_l_1152_ = lean_ctor_get(v_l_1053_, 3);
if (lean_obj_tag(v_l_1152_) == 0)
{
lean_object* v_r_1153_; 
lean_inc_ref(v_l_1152_);
v_r_1153_ = lean_ctor_get(v_l_1053_, 4);
lean_inc(v_r_1153_);
if (lean_obj_tag(v_r_1153_) == 0)
{
lean_object* v_size_1154_; lean_object* v_k_1155_; lean_object* v_v_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1169_; 
v_size_1154_ = lean_ctor_get(v_l_1053_, 0);
v_k_1155_ = lean_ctor_get(v_l_1053_, 1);
v_v_1156_ = lean_ctor_get(v_l_1053_, 2);
v_isSharedCheck_1169_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1169_ == 0)
{
lean_object* v_unused_1170_; lean_object* v_unused_1171_; 
v_unused_1170_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1170_);
v_unused_1171_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1171_);
v___x_1158_ = v_l_1053_;
v_isShared_1159_ = v_isSharedCheck_1169_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_v_1156_);
lean_inc(v_k_1155_);
lean_inc(v_size_1154_);
lean_dec(v_l_1053_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1169_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v_size_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1164_; 
v_size_1160_ = lean_ctor_get(v_r_1153_, 0);
v___x_1161_ = lean_nat_add(v___x_1061_, v_size_1154_);
lean_dec(v_size_1154_);
v___x_1162_ = lean_nat_add(v___x_1061_, v_size_1160_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 4, v_impl_1060_);
lean_ctor_set(v___x_1158_, 3, v_r_1153_);
lean_ctor_set(v___x_1158_, 2, v_v_1052_);
lean_ctor_set(v___x_1158_, 1, v_k_1051_);
lean_ctor_set(v___x_1158_, 0, v___x_1162_);
v___x_1164_ = v___x_1158_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1162_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1168_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1168_, 3, v_r_1153_);
lean_ctor_set(v_reuseFailAlloc_1168_, 4, v_impl_1060_);
v___x_1164_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v___x_1164_);
lean_ctor_set(v___x_1056_, 3, v_l_1152_);
lean_ctor_set(v___x_1056_, 2, v_v_1156_);
lean_ctor_set(v___x_1056_, 1, v_k_1155_);
lean_ctor_set(v___x_1056_, 0, v___x_1161_);
v___x_1166_ = v___x_1056_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_k_1155_);
lean_ctor_set(v_reuseFailAlloc_1167_, 2, v_v_1156_);
lean_ctor_set(v_reuseFailAlloc_1167_, 3, v_l_1152_);
lean_ctor_set(v_reuseFailAlloc_1167_, 4, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
else
{
lean_object* v_k_1172_; lean_object* v_v_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1184_; 
v_k_1172_ = lean_ctor_get(v_l_1053_, 1);
v_v_1173_ = lean_ctor_get(v_l_1053_, 2);
v_isSharedCheck_1184_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1184_ == 0)
{
lean_object* v_unused_1185_; lean_object* v_unused_1186_; lean_object* v_unused_1187_; 
v_unused_1185_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1185_);
v_unused_1186_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1186_);
v_unused_1187_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1187_);
v___x_1175_ = v_l_1053_;
v_isShared_1176_ = v_isSharedCheck_1184_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_v_1173_);
lean_inc(v_k_1172_);
lean_dec(v_l_1053_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1184_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1177_; lean_object* v___x_1179_; 
v___x_1177_ = lean_unsigned_to_nat(3u);
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 3, v_r_1153_);
lean_ctor_set(v___x_1175_, 2, v_v_1052_);
lean_ctor_set(v___x_1175_, 1, v_k_1051_);
lean_ctor_set(v___x_1175_, 0, v___x_1061_);
v___x_1179_ = v___x_1175_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1183_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1183_, 3, v_r_1153_);
lean_ctor_set(v_reuseFailAlloc_1183_, 4, v_r_1153_);
v___x_1179_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
lean_object* v___x_1181_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v___x_1179_);
lean_ctor_set(v___x_1056_, 3, v_l_1152_);
lean_ctor_set(v___x_1056_, 2, v_v_1173_);
lean_ctor_set(v___x_1056_, 1, v_k_1172_);
lean_ctor_set(v___x_1056_, 0, v___x_1177_);
v___x_1181_ = v___x_1056_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v___x_1177_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v_k_1172_);
lean_ctor_set(v_reuseFailAlloc_1182_, 2, v_v_1173_);
lean_ctor_set(v_reuseFailAlloc_1182_, 3, v_l_1152_);
lean_ctor_set(v_reuseFailAlloc_1182_, 4, v___x_1179_);
v___x_1181_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
return v___x_1181_;
}
}
}
}
}
else
{
lean_object* v_r_1188_; 
v_r_1188_ = lean_ctor_get(v_l_1053_, 4);
lean_inc(v_r_1188_);
if (lean_obj_tag(v_r_1188_) == 0)
{
lean_object* v_k_1189_; lean_object* v_v_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1213_; 
lean_inc(v_l_1152_);
v_k_1189_ = lean_ctor_get(v_l_1053_, 1);
v_v_1190_ = lean_ctor_get(v_l_1053_, 2);
v_isSharedCheck_1213_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1213_ == 0)
{
lean_object* v_unused_1214_; lean_object* v_unused_1215_; lean_object* v_unused_1216_; 
v_unused_1214_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1214_);
v_unused_1215_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1215_);
v_unused_1216_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1216_);
v___x_1192_ = v_l_1053_;
v_isShared_1193_ = v_isSharedCheck_1213_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_v_1190_);
lean_inc(v_k_1189_);
lean_dec(v_l_1053_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1213_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v_k_1194_; lean_object* v_v_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1209_; 
v_k_1194_ = lean_ctor_get(v_r_1188_, 1);
v_v_1195_ = lean_ctor_get(v_r_1188_, 2);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_r_1188_);
if (v_isSharedCheck_1209_ == 0)
{
lean_object* v_unused_1210_; lean_object* v_unused_1211_; lean_object* v_unused_1212_; 
v_unused_1210_ = lean_ctor_get(v_r_1188_, 4);
lean_dec(v_unused_1210_);
v_unused_1211_ = lean_ctor_get(v_r_1188_, 3);
lean_dec(v_unused_1211_);
v_unused_1212_ = lean_ctor_get(v_r_1188_, 0);
lean_dec(v_unused_1212_);
v___x_1197_ = v_r_1188_;
v_isShared_1198_ = v_isSharedCheck_1209_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_v_1195_);
lean_inc(v_k_1194_);
lean_dec(v_r_1188_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1209_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1199_; lean_object* v___x_1201_; 
v___x_1199_ = lean_unsigned_to_nat(3u);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 4, v_l_1152_);
lean_ctor_set(v___x_1197_, 3, v_l_1152_);
lean_ctor_set(v___x_1197_, 2, v_v_1190_);
lean_ctor_set(v___x_1197_, 1, v_k_1189_);
lean_ctor_set(v___x_1197_, 0, v___x_1061_);
v___x_1201_ = v___x_1197_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_k_1189_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_v_1190_);
lean_ctor_set(v_reuseFailAlloc_1208_, 3, v_l_1152_);
lean_ctor_set(v_reuseFailAlloc_1208_, 4, v_l_1152_);
v___x_1201_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
lean_object* v___x_1203_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 4, v_l_1152_);
lean_ctor_set(v___x_1192_, 2, v_v_1052_);
lean_ctor_set(v___x_1192_, 1, v_k_1051_);
lean_ctor_set(v___x_1192_, 0, v___x_1061_);
v___x_1203_ = v___x_1192_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1207_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1207_, 3, v_l_1152_);
lean_ctor_set(v_reuseFailAlloc_1207_, 4, v_l_1152_);
v___x_1203_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_object* v___x_1205_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v___x_1203_);
lean_ctor_set(v___x_1056_, 3, v___x_1201_);
lean_ctor_set(v___x_1056_, 2, v_v_1195_);
lean_ctor_set(v___x_1056_, 1, v_k_1194_);
lean_ctor_set(v___x_1056_, 0, v___x_1199_);
v___x_1205_ = v___x_1056_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v___x_1199_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_k_1194_);
lean_ctor_set(v_reuseFailAlloc_1206_, 2, v_v_1195_);
lean_ctor_set(v_reuseFailAlloc_1206_, 3, v___x_1201_);
lean_ctor_set(v_reuseFailAlloc_1206_, 4, v___x_1203_);
v___x_1205_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
return v___x_1205_;
}
}
}
}
}
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1219_; 
v___x_1217_ = lean_unsigned_to_nat(2u);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_r_1188_);
lean_ctor_set(v___x_1056_, 0, v___x_1217_);
v___x_1219_ = v___x_1056_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___x_1217_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1220_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1220_, 3, v_l_1053_);
lean_ctor_set(v_reuseFailAlloc_1220_, 4, v_r_1188_);
v___x_1219_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
return v___x_1219_;
}
}
}
}
else
{
lean_object* v___x_1222_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_l_1053_);
lean_ctor_set(v___x_1056_, 0, v___x_1061_);
v___x_1222_ = v___x_1056_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1223_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1223_, 3, v_l_1053_);
lean_ctor_set(v_reuseFailAlloc_1223_, 4, v_l_1053_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
}
else
{
lean_del_object(v___x_1056_);
lean_dec(v_v_1052_);
lean_dec(v_k_1051_);
if (lean_obj_tag(v_l_1053_) == 0)
{
if (lean_obj_tag(v_r_1054_) == 0)
{
lean_object* v_size_1224_; lean_object* v_k_1225_; lean_object* v_v_1226_; lean_object* v_l_1227_; lean_object* v_r_1228_; lean_object* v_size_1229_; lean_object* v_k_1230_; lean_object* v_v_1231_; lean_object* v_l_1232_; lean_object* v_r_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v_size_1224_ = lean_ctor_get(v_l_1053_, 0);
v_k_1225_ = lean_ctor_get(v_l_1053_, 1);
v_v_1226_ = lean_ctor_get(v_l_1053_, 2);
v_l_1227_ = lean_ctor_get(v_l_1053_, 3);
v_r_1228_ = lean_ctor_get(v_l_1053_, 4);
lean_inc(v_r_1228_);
v_size_1229_ = lean_ctor_get(v_r_1054_, 0);
v_k_1230_ = lean_ctor_get(v_r_1054_, 1);
v_v_1231_ = lean_ctor_get(v_r_1054_, 2);
v_l_1232_ = lean_ctor_get(v_r_1054_, 3);
lean_inc(v_l_1232_);
v_r_1233_ = lean_ctor_get(v_r_1054_, 4);
v___x_1234_ = lean_unsigned_to_nat(1u);
v___x_1235_ = lean_nat_dec_lt(v_size_1224_, v_size_1229_);
if (v___x_1235_ == 0)
{
lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1371_; 
lean_inc(v_l_1227_);
lean_inc(v_v_1226_);
lean_inc(v_k_1225_);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1371_ == 0)
{
lean_object* v_unused_1372_; lean_object* v_unused_1373_; lean_object* v_unused_1374_; lean_object* v_unused_1375_; lean_object* v_unused_1376_; 
v_unused_1372_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1372_);
v_unused_1373_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1373_);
v_unused_1374_ = lean_ctor_get(v_l_1053_, 2);
lean_dec(v_unused_1374_);
v_unused_1375_ = lean_ctor_get(v_l_1053_, 1);
lean_dec(v_unused_1375_);
v_unused_1376_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1376_);
v___x_1237_ = v_l_1053_;
v_isShared_1238_ = v_isSharedCheck_1371_;
goto v_resetjp_1236_;
}
else
{
lean_dec(v_l_1053_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1371_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1239_; lean_object* v_tree_1240_; 
v___x_1239_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1225_, v_v_1226_, v_l_1227_, v_r_1228_);
v_tree_1240_ = lean_ctor_get(v___x_1239_, 2);
if (lean_obj_tag(v_tree_1240_) == 0)
{
lean_object* v_k_1241_; lean_object* v_v_1242_; lean_object* v_size_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; 
lean_inc_ref(v_tree_1240_);
v_k_1241_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_k_1241_);
v_v_1242_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_v_1242_);
lean_dec_ref(v___x_1239_);
v_size_1243_ = lean_ctor_get(v_tree_1240_, 0);
v___x_1244_ = lean_unsigned_to_nat(3u);
v___x_1245_ = lean_nat_mul(v___x_1244_, v_size_1243_);
v___x_1246_ = lean_nat_dec_lt(v___x_1245_, v_size_1229_);
lean_dec(v___x_1245_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1250_; 
lean_dec(v_l_1232_);
v___x_1247_ = lean_nat_add(v___x_1234_, v_size_1243_);
v___x_1248_ = lean_nat_add(v___x_1247_, v_size_1229_);
lean_dec(v___x_1247_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v_r_1054_);
lean_ctor_set(v___x_1237_, 3, v_tree_1240_);
lean_ctor_set(v___x_1237_, 2, v_v_1242_);
lean_ctor_set(v___x_1237_, 1, v_k_1241_);
lean_ctor_set(v___x_1237_, 0, v___x_1248_);
v___x_1250_ = v___x_1237_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___x_1248_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v_k_1241_);
lean_ctor_set(v_reuseFailAlloc_1251_, 2, v_v_1242_);
lean_ctor_set(v_reuseFailAlloc_1251_, 3, v_tree_1240_);
lean_ctor_set(v_reuseFailAlloc_1251_, 4, v_r_1054_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
else
{
lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1306_; 
lean_inc(v_r_1233_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
lean_inc(v_size_1229_);
v_isSharedCheck_1306_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1306_ == 0)
{
lean_object* v_unused_1307_; lean_object* v_unused_1308_; lean_object* v_unused_1309_; lean_object* v_unused_1310_; lean_object* v_unused_1311_; 
v_unused_1307_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1307_);
v_unused_1308_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1308_);
v_unused_1309_ = lean_ctor_get(v_r_1054_, 2);
lean_dec(v_unused_1309_);
v_unused_1310_ = lean_ctor_get(v_r_1054_, 1);
lean_dec(v_unused_1310_);
v_unused_1311_ = lean_ctor_get(v_r_1054_, 0);
lean_dec(v_unused_1311_);
v___x_1253_ = v_r_1054_;
v_isShared_1254_ = v_isSharedCheck_1306_;
goto v_resetjp_1252_;
}
else
{
lean_dec(v_r_1054_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1306_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v_size_1255_; lean_object* v_k_1256_; lean_object* v_v_1257_; lean_object* v_l_1258_; lean_object* v_r_1259_; lean_object* v_size_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; 
v_size_1255_ = lean_ctor_get(v_l_1232_, 0);
v_k_1256_ = lean_ctor_get(v_l_1232_, 1);
v_v_1257_ = lean_ctor_get(v_l_1232_, 2);
v_l_1258_ = lean_ctor_get(v_l_1232_, 3);
v_r_1259_ = lean_ctor_get(v_l_1232_, 4);
v_size_1260_ = lean_ctor_get(v_r_1233_, 0);
v___x_1261_ = lean_unsigned_to_nat(2u);
v___x_1262_ = lean_nat_mul(v___x_1261_, v_size_1260_);
v___x_1263_ = lean_nat_dec_lt(v_size_1255_, v___x_1262_);
lean_dec(v___x_1262_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1291_; 
lean_inc(v_r_1259_);
lean_inc(v_l_1258_);
lean_inc(v_v_1257_);
lean_inc(v_k_1256_);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_l_1232_);
if (v_isSharedCheck_1291_ == 0)
{
lean_object* v_unused_1292_; lean_object* v_unused_1293_; lean_object* v_unused_1294_; lean_object* v_unused_1295_; lean_object* v_unused_1296_; 
v_unused_1292_ = lean_ctor_get(v_l_1232_, 4);
lean_dec(v_unused_1292_);
v_unused_1293_ = lean_ctor_get(v_l_1232_, 3);
lean_dec(v_unused_1293_);
v_unused_1294_ = lean_ctor_get(v_l_1232_, 2);
lean_dec(v_unused_1294_);
v_unused_1295_ = lean_ctor_get(v_l_1232_, 1);
lean_dec(v_unused_1295_);
v_unused_1296_ = lean_ctor_get(v_l_1232_, 0);
lean_dec(v_unused_1296_);
v___x_1265_ = v_l_1232_;
v_isShared_1266_ = v_isSharedCheck_1291_;
goto v_resetjp_1264_;
}
else
{
lean_dec(v_l_1232_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1291_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1281_; 
v___x_1267_ = lean_nat_add(v___x_1234_, v_size_1243_);
v___x_1268_ = lean_nat_add(v___x_1267_, v_size_1229_);
lean_dec(v_size_1229_);
if (lean_obj_tag(v_l_1258_) == 0)
{
lean_object* v_size_1289_; 
v_size_1289_ = lean_ctor_get(v_l_1258_, 0);
lean_inc(v_size_1289_);
v___y_1281_ = v_size_1289_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_unsigned_to_nat(0u);
v___y_1281_ = v___x_1290_;
goto v___jp_1280_;
}
v___jp_1269_:
{
lean_object* v___x_1273_; lean_object* v___x_1275_; 
v___x_1273_ = lean_nat_add(v___y_1271_, v___y_1272_);
lean_dec(v___y_1272_);
lean_dec(v___y_1271_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 4, v_r_1233_);
lean_ctor_set(v___x_1265_, 3, v_r_1259_);
lean_ctor_set(v___x_1265_, 2, v_v_1231_);
lean_ctor_set(v___x_1265_, 1, v_k_1230_);
lean_ctor_set(v___x_1265_, 0, v___x_1273_);
v___x_1275_ = v___x_1265_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1279_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1279_, 3, v_r_1259_);
lean_ctor_set(v_reuseFailAlloc_1279_, 4, v_r_1233_);
v___x_1275_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
lean_object* v___x_1277_; 
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 4, v___x_1275_);
lean_ctor_set(v___x_1253_, 3, v___y_1270_);
lean_ctor_set(v___x_1253_, 2, v_v_1257_);
lean_ctor_set(v___x_1253_, 1, v_k_1256_);
lean_ctor_set(v___x_1253_, 0, v___x_1268_);
v___x_1277_ = v___x_1253_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1268_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v_k_1256_);
lean_ctor_set(v_reuseFailAlloc_1278_, 2, v_v_1257_);
lean_ctor_set(v_reuseFailAlloc_1278_, 3, v___y_1270_);
lean_ctor_set(v_reuseFailAlloc_1278_, 4, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
return v___x_1277_;
}
}
}
v___jp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1282_ = lean_nat_add(v___x_1267_, v___y_1281_);
lean_dec(v___y_1281_);
lean_dec(v___x_1267_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v_l_1258_);
lean_ctor_set(v___x_1237_, 3, v_tree_1240_);
lean_ctor_set(v___x_1237_, 2, v_v_1242_);
lean_ctor_set(v___x_1237_, 1, v_k_1241_);
lean_ctor_set(v___x_1237_, 0, v___x_1282_);
v___x_1284_ = v___x_1237_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_k_1241_);
lean_ctor_set(v_reuseFailAlloc_1288_, 2, v_v_1242_);
lean_ctor_set(v_reuseFailAlloc_1288_, 3, v_tree_1240_);
lean_ctor_set(v_reuseFailAlloc_1288_, 4, v_l_1258_);
v___x_1284_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_nat_add(v___x_1234_, v_size_1260_);
if (lean_obj_tag(v_r_1259_) == 0)
{
lean_object* v_size_1286_; 
v_size_1286_ = lean_ctor_get(v_r_1259_, 0);
lean_inc(v_size_1286_);
v___y_1270_ = v___x_1284_;
v___y_1271_ = v___x_1285_;
v___y_1272_ = v_size_1286_;
goto v___jp_1269_;
}
else
{
lean_object* v___x_1287_; 
v___x_1287_ = lean_unsigned_to_nat(0u);
v___y_1270_ = v___x_1284_;
v___y_1271_ = v___x_1285_;
v___y_1272_ = v___x_1287_;
goto v___jp_1269_;
}
}
}
}
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1301_; 
v___x_1297_ = lean_nat_add(v___x_1234_, v_size_1243_);
v___x_1298_ = lean_nat_add(v___x_1297_, v_size_1229_);
lean_dec(v_size_1229_);
v___x_1299_ = lean_nat_add(v___x_1297_, v_size_1255_);
lean_dec(v___x_1297_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 4, v_l_1232_);
lean_ctor_set(v___x_1253_, 3, v_tree_1240_);
lean_ctor_set(v___x_1253_, 2, v_v_1242_);
lean_ctor_set(v___x_1253_, 1, v_k_1241_);
lean_ctor_set(v___x_1253_, 0, v___x_1299_);
v___x_1301_ = v___x_1253_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v_k_1241_);
lean_ctor_set(v_reuseFailAlloc_1305_, 2, v_v_1242_);
lean_ctor_set(v_reuseFailAlloc_1305_, 3, v_tree_1240_);
lean_ctor_set(v_reuseFailAlloc_1305_, 4, v_l_1232_);
v___x_1301_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
lean_object* v___x_1303_; 
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v_r_1233_);
lean_ctor_set(v___x_1237_, 3, v___x_1301_);
lean_ctor_set(v___x_1237_, 2, v_v_1231_);
lean_ctor_set(v___x_1237_, 1, v_k_1230_);
lean_ctor_set(v___x_1237_, 0, v___x_1298_);
v___x_1303_ = v___x_1237_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v___x_1298_);
lean_ctor_set(v_reuseFailAlloc_1304_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1304_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1304_, 3, v___x_1301_);
lean_ctor_set(v_reuseFailAlloc_1304_, 4, v_r_1233_);
v___x_1303_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
return v___x_1303_;
}
}
}
}
}
}
else
{
lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1365_; 
lean_inc(v_r_1233_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
lean_inc(v_size_1229_);
v_isSharedCheck_1365_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1365_ == 0)
{
lean_object* v_unused_1366_; lean_object* v_unused_1367_; lean_object* v_unused_1368_; lean_object* v_unused_1369_; lean_object* v_unused_1370_; 
v_unused_1366_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1366_);
v_unused_1367_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1367_);
v_unused_1368_ = lean_ctor_get(v_r_1054_, 2);
lean_dec(v_unused_1368_);
v_unused_1369_ = lean_ctor_get(v_r_1054_, 1);
lean_dec(v_unused_1369_);
v_unused_1370_ = lean_ctor_get(v_r_1054_, 0);
lean_dec(v_unused_1370_);
v___x_1313_ = v_r_1054_;
v_isShared_1314_ = v_isSharedCheck_1365_;
goto v_resetjp_1312_;
}
else
{
lean_dec(v_r_1054_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1365_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
if (lean_obj_tag(v_l_1232_) == 0)
{
if (lean_obj_tag(v_r_1233_) == 0)
{
lean_object* v_k_1315_; lean_object* v_v_1316_; lean_object* v_size_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1321_; 
lean_inc(v_tree_1240_);
v_k_1315_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_k_1315_);
v_v_1316_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_v_1316_);
lean_dec_ref(v___x_1239_);
v_size_1317_ = lean_ctor_get(v_l_1232_, 0);
v___x_1318_ = lean_nat_add(v___x_1234_, v_size_1229_);
lean_dec(v_size_1229_);
v___x_1319_ = lean_nat_add(v___x_1234_, v_size_1317_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v_l_1232_);
lean_ctor_set(v___x_1313_, 3, v_tree_1240_);
lean_ctor_set(v___x_1313_, 2, v_v_1316_);
lean_ctor_set(v___x_1313_, 1, v_k_1315_);
lean_ctor_set(v___x_1313_, 0, v___x_1319_);
v___x_1321_ = v___x_1313_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1319_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v_k_1315_);
lean_ctor_set(v_reuseFailAlloc_1325_, 2, v_v_1316_);
lean_ctor_set(v_reuseFailAlloc_1325_, 3, v_tree_1240_);
lean_ctor_set(v_reuseFailAlloc_1325_, 4, v_l_1232_);
v___x_1321_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
lean_object* v___x_1323_; 
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v_r_1233_);
lean_ctor_set(v___x_1237_, 3, v___x_1321_);
lean_ctor_set(v___x_1237_, 2, v_v_1231_);
lean_ctor_set(v___x_1237_, 1, v_k_1230_);
lean_ctor_set(v___x_1237_, 0, v___x_1318_);
v___x_1323_ = v___x_1237_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v___x_1318_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1324_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1324_, 3, v___x_1321_);
lean_ctor_set(v_reuseFailAlloc_1324_, 4, v_r_1233_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
}
else
{
lean_object* v_k_1326_; lean_object* v_v_1327_; lean_object* v_k_1328_; lean_object* v_v_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1343_; 
lean_dec(v_size_1229_);
v_k_1326_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_k_1326_);
v_v_1327_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_v_1327_);
lean_dec_ref(v___x_1239_);
v_k_1328_ = lean_ctor_get(v_l_1232_, 1);
v_v_1329_ = lean_ctor_get(v_l_1232_, 2);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_l_1232_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; lean_object* v_unused_1345_; lean_object* v_unused_1346_; 
v_unused_1344_ = lean_ctor_get(v_l_1232_, 4);
lean_dec(v_unused_1344_);
v_unused_1345_ = lean_ctor_get(v_l_1232_, 3);
lean_dec(v_unused_1345_);
v_unused_1346_ = lean_ctor_get(v_l_1232_, 0);
lean_dec(v_unused_1346_);
v___x_1331_ = v_l_1232_;
v_isShared_1332_ = v_isSharedCheck_1343_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_v_1329_);
lean_inc(v_k_1328_);
lean_dec(v_l_1232_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1343_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1333_ = lean_unsigned_to_nat(3u);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 4, v_r_1233_);
lean_ctor_set(v___x_1331_, 3, v_r_1233_);
lean_ctor_set(v___x_1331_, 2, v_v_1327_);
lean_ctor_set(v___x_1331_, 1, v_k_1326_);
lean_ctor_set(v___x_1331_, 0, v___x_1234_);
v___x_1335_ = v___x_1331_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_k_1326_);
lean_ctor_set(v_reuseFailAlloc_1342_, 2, v_v_1327_);
lean_ctor_set(v_reuseFailAlloc_1342_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1342_, 4, v_r_1233_);
v___x_1335_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1337_; 
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 3, v_r_1233_);
lean_ctor_set(v___x_1313_, 0, v___x_1234_);
v___x_1337_ = v___x_1313_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1341_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1341_, 4, v_r_1233_);
v___x_1337_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1339_; 
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v___x_1337_);
lean_ctor_set(v___x_1237_, 3, v___x_1335_);
lean_ctor_set(v___x_1237_, 2, v_v_1329_);
lean_ctor_set(v___x_1237_, 1, v_k_1328_);
lean_ctor_set(v___x_1237_, 0, v___x_1333_);
v___x_1339_ = v___x_1237_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_k_1328_);
lean_ctor_set(v_reuseFailAlloc_1340_, 2, v_v_1329_);
lean_ctor_set(v_reuseFailAlloc_1340_, 3, v___x_1335_);
lean_ctor_set(v_reuseFailAlloc_1340_, 4, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
return v___x_1339_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1233_) == 0)
{
lean_object* v_k_1347_; lean_object* v_v_1348_; lean_object* v___x_1349_; lean_object* v___x_1351_; 
lean_dec(v_size_1229_);
v_k_1347_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_k_1347_);
v_v_1348_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_v_1348_);
lean_dec_ref(v___x_1239_);
v___x_1349_ = lean_unsigned_to_nat(3u);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v_l_1232_);
lean_ctor_set(v___x_1313_, 2, v_v_1348_);
lean_ctor_set(v___x_1313_, 1, v_k_1347_);
lean_ctor_set(v___x_1313_, 0, v___x_1234_);
v___x_1351_ = v___x_1313_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_k_1347_);
lean_ctor_set(v_reuseFailAlloc_1355_, 2, v_v_1348_);
lean_ctor_set(v_reuseFailAlloc_1355_, 3, v_l_1232_);
lean_ctor_set(v_reuseFailAlloc_1355_, 4, v_l_1232_);
v___x_1351_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
lean_object* v___x_1353_; 
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v_r_1233_);
lean_ctor_set(v___x_1237_, 3, v___x_1351_);
lean_ctor_set(v___x_1237_, 2, v_v_1231_);
lean_ctor_set(v___x_1237_, 1, v_k_1230_);
lean_ctor_set(v___x_1237_, 0, v___x_1349_);
v___x_1353_ = v___x_1237_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1349_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1354_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1354_, 3, v___x_1351_);
lean_ctor_set(v_reuseFailAlloc_1354_, 4, v_r_1233_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
else
{
lean_object* v_k_1356_; lean_object* v_v_1357_; lean_object* v___x_1359_; 
v_k_1356_ = lean_ctor_get(v___x_1239_, 0);
lean_inc(v_k_1356_);
v_v_1357_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_v_1357_);
lean_dec_ref(v___x_1239_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 3, v_r_1233_);
v___x_1359_ = v___x_1313_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_size_1229_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v_k_1230_);
lean_ctor_set(v_reuseFailAlloc_1364_, 2, v_v_1231_);
lean_ctor_set(v_reuseFailAlloc_1364_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1364_, 4, v_r_1233_);
v___x_1359_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1360_; lean_object* v___x_1362_; 
v___x_1360_ = lean_unsigned_to_nat(2u);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 4, v___x_1359_);
lean_ctor_set(v___x_1237_, 3, v_r_1233_);
lean_ctor_set(v___x_1237_, 2, v_v_1357_);
lean_ctor_set(v___x_1237_, 1, v_k_1356_);
lean_ctor_set(v___x_1237_, 0, v___x_1360_);
v___x_1362_ = v___x_1237_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1360_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_k_1356_);
lean_ctor_set(v_reuseFailAlloc_1363_, 2, v_v_1357_);
lean_ctor_set(v_reuseFailAlloc_1363_, 3, v_r_1233_);
lean_ctor_set(v_reuseFailAlloc_1363_, 4, v___x_1359_);
v___x_1362_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
return v___x_1362_;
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
lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1529_; 
lean_inc(v_r_1233_);
lean_inc(v_v_1231_);
lean_inc(v_k_1230_);
v_isSharedCheck_1529_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1529_ == 0)
{
lean_object* v_unused_1530_; lean_object* v_unused_1531_; lean_object* v_unused_1532_; lean_object* v_unused_1533_; lean_object* v_unused_1534_; 
v_unused_1530_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1530_);
v_unused_1531_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1531_);
v_unused_1532_ = lean_ctor_get(v_r_1054_, 2);
lean_dec(v_unused_1532_);
v_unused_1533_ = lean_ctor_get(v_r_1054_, 1);
lean_dec(v_unused_1533_);
v_unused_1534_ = lean_ctor_get(v_r_1054_, 0);
lean_dec(v_unused_1534_);
v___x_1378_ = v_r_1054_;
v_isShared_1379_ = v_isSharedCheck_1529_;
goto v_resetjp_1377_;
}
else
{
lean_dec(v_r_1054_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1529_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1380_; lean_object* v_tree_1381_; 
v___x_1380_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1230_, v_v_1231_, v_l_1232_, v_r_1233_);
v_tree_1381_ = lean_ctor_get(v___x_1380_, 2);
lean_inc(v_tree_1381_);
if (lean_obj_tag(v_tree_1381_) == 0)
{
lean_object* v_k_1382_; lean_object* v_v_1383_; lean_object* v_size_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; 
v_k_1382_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_k_1382_);
v_v_1383_ = lean_ctor_get(v___x_1380_, 1);
lean_inc(v_v_1383_);
lean_dec_ref(v___x_1380_);
v_size_1384_ = lean_ctor_get(v_tree_1381_, 0);
v___x_1385_ = lean_unsigned_to_nat(3u);
v___x_1386_ = lean_nat_mul(v___x_1385_, v_size_1384_);
v___x_1387_ = lean_nat_dec_lt(v___x_1386_, v_size_1224_);
lean_dec(v___x_1386_);
if (v___x_1387_ == 0)
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1391_; 
lean_dec(v_r_1228_);
v___x_1388_ = lean_nat_add(v___x_1234_, v_size_1224_);
v___x_1389_ = lean_nat_add(v___x_1388_, v_size_1384_);
lean_dec(v___x_1388_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_tree_1381_);
lean_ctor_set(v___x_1378_, 3, v_l_1053_);
lean_ctor_set(v___x_1378_, 2, v_v_1383_);
lean_ctor_set(v___x_1378_, 1, v_k_1382_);
lean_ctor_set(v___x_1378_, 0, v___x_1389_);
v___x_1391_ = v___x_1378_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v___x_1389_);
lean_ctor_set(v_reuseFailAlloc_1392_, 1, v_k_1382_);
lean_ctor_set(v_reuseFailAlloc_1392_, 2, v_v_1383_);
lean_ctor_set(v_reuseFailAlloc_1392_, 3, v_l_1053_);
lean_ctor_set(v_reuseFailAlloc_1392_, 4, v_tree_1381_);
v___x_1391_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
return v___x_1391_;
}
}
else
{
lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1458_; 
lean_inc(v_l_1227_);
lean_inc(v_v_1226_);
lean_inc(v_k_1225_);
lean_inc(v_size_1224_);
v_isSharedCheck_1458_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1458_ == 0)
{
lean_object* v_unused_1459_; lean_object* v_unused_1460_; lean_object* v_unused_1461_; lean_object* v_unused_1462_; lean_object* v_unused_1463_; 
v_unused_1459_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1459_);
v_unused_1460_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1460_);
v_unused_1461_ = lean_ctor_get(v_l_1053_, 2);
lean_dec(v_unused_1461_);
v_unused_1462_ = lean_ctor_get(v_l_1053_, 1);
lean_dec(v_unused_1462_);
v_unused_1463_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1463_);
v___x_1394_ = v_l_1053_;
v_isShared_1395_ = v_isSharedCheck_1458_;
goto v_resetjp_1393_;
}
else
{
lean_dec(v_l_1053_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1458_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v_size_1396_; lean_object* v_size_1397_; lean_object* v_k_1398_; lean_object* v_v_1399_; lean_object* v_l_1400_; lean_object* v_r_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
v_size_1396_ = lean_ctor_get(v_l_1227_, 0);
v_size_1397_ = lean_ctor_get(v_r_1228_, 0);
v_k_1398_ = lean_ctor_get(v_r_1228_, 1);
v_v_1399_ = lean_ctor_get(v_r_1228_, 2);
v_l_1400_ = lean_ctor_get(v_r_1228_, 3);
v_r_1401_ = lean_ctor_get(v_r_1228_, 4);
v___x_1402_ = lean_unsigned_to_nat(2u);
v___x_1403_ = lean_nat_mul(v___x_1402_, v_size_1396_);
v___x_1404_ = lean_nat_dec_lt(v_size_1397_, v___x_1403_);
lean_dec(v___x_1403_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1442_; 
lean_inc(v_r_1401_);
lean_inc(v_l_1400_);
lean_inc(v_v_1399_);
lean_inc(v_k_1398_);
lean_del_object(v___x_1394_);
v_isSharedCheck_1442_ = !lean_is_exclusive(v_r_1228_);
if (v_isSharedCheck_1442_ == 0)
{
lean_object* v_unused_1443_; lean_object* v_unused_1444_; lean_object* v_unused_1445_; lean_object* v_unused_1446_; lean_object* v_unused_1447_; 
v_unused_1443_ = lean_ctor_get(v_r_1228_, 4);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_r_1228_, 3);
lean_dec(v_unused_1444_);
v_unused_1445_ = lean_ctor_get(v_r_1228_, 2);
lean_dec(v_unused_1445_);
v_unused_1446_ = lean_ctor_get(v_r_1228_, 1);
lean_dec(v_unused_1446_);
v_unused_1447_ = lean_ctor_get(v_r_1228_, 0);
lean_dec(v_unused_1447_);
v___x_1406_ = v_r_1228_;
v_isShared_1407_ = v_isSharedCheck_1442_;
goto v_resetjp_1405_;
}
else
{
lean_dec(v_r_1228_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1442_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___y_1413_; lean_object* v___x_1430_; lean_object* v___y_1432_; 
v___x_1408_ = lean_nat_add(v___x_1234_, v_size_1224_);
lean_dec(v_size_1224_);
v___x_1409_ = lean_nat_add(v___x_1408_, v_size_1384_);
lean_dec(v___x_1408_);
v___x_1430_ = lean_nat_add(v___x_1234_, v_size_1396_);
if (lean_obj_tag(v_l_1400_) == 0)
{
lean_object* v_size_1440_; 
v_size_1440_ = lean_ctor_get(v_l_1400_, 0);
lean_inc(v_size_1440_);
v___y_1432_ = v_size_1440_;
goto v___jp_1431_;
}
else
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_unsigned_to_nat(0u);
v___y_1432_ = v___x_1441_;
goto v___jp_1431_;
}
v___jp_1410_:
{
lean_object* v___x_1414_; lean_object* v___x_1416_; 
v___x_1414_ = lean_nat_add(v___y_1412_, v___y_1413_);
lean_dec(v___y_1413_);
lean_dec(v___y_1412_);
lean_inc_ref(v_tree_1381_);
if (v_isShared_1407_ == 0)
{
lean_ctor_set(v___x_1406_, 4, v_tree_1381_);
lean_ctor_set(v___x_1406_, 3, v_r_1401_);
lean_ctor_set(v___x_1406_, 2, v_v_1383_);
lean_ctor_set(v___x_1406_, 1, v_k_1382_);
lean_ctor_set(v___x_1406_, 0, v___x_1414_);
v___x_1416_ = v___x_1406_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1429_; 
v_reuseFailAlloc_1429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1429_, 0, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1429_, 1, v_k_1382_);
lean_ctor_set(v_reuseFailAlloc_1429_, 2, v_v_1383_);
lean_ctor_set(v_reuseFailAlloc_1429_, 3, v_r_1401_);
lean_ctor_set(v_reuseFailAlloc_1429_, 4, v_tree_1381_);
v___x_1416_ = v_reuseFailAlloc_1429_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1423_; 
v_isSharedCheck_1423_ = !lean_is_exclusive(v_tree_1381_);
if (v_isSharedCheck_1423_ == 0)
{
lean_object* v_unused_1424_; lean_object* v_unused_1425_; lean_object* v_unused_1426_; lean_object* v_unused_1427_; lean_object* v_unused_1428_; 
v_unused_1424_ = lean_ctor_get(v_tree_1381_, 4);
lean_dec(v_unused_1424_);
v_unused_1425_ = lean_ctor_get(v_tree_1381_, 3);
lean_dec(v_unused_1425_);
v_unused_1426_ = lean_ctor_get(v_tree_1381_, 2);
lean_dec(v_unused_1426_);
v_unused_1427_ = lean_ctor_get(v_tree_1381_, 1);
lean_dec(v_unused_1427_);
v_unused_1428_ = lean_ctor_get(v_tree_1381_, 0);
lean_dec(v_unused_1428_);
v___x_1418_ = v_tree_1381_;
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
else
{
lean_dec(v_tree_1381_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1421_; 
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 4, v___x_1416_);
lean_ctor_set(v___x_1418_, 3, v___y_1411_);
lean_ctor_set(v___x_1418_, 2, v_v_1399_);
lean_ctor_set(v___x_1418_, 1, v_k_1398_);
lean_ctor_set(v___x_1418_, 0, v___x_1409_);
v___x_1421_ = v___x_1418_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1422_, 1, v_k_1398_);
lean_ctor_set(v_reuseFailAlloc_1422_, 2, v_v_1399_);
lean_ctor_set(v_reuseFailAlloc_1422_, 3, v___y_1411_);
lean_ctor_set(v_reuseFailAlloc_1422_, 4, v___x_1416_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
return v___x_1421_;
}
}
}
}
v___jp_1431_:
{
lean_object* v___x_1433_; lean_object* v___x_1435_; 
v___x_1433_ = lean_nat_add(v___x_1430_, v___y_1432_);
lean_dec(v___y_1432_);
lean_dec(v___x_1430_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_l_1400_);
lean_ctor_set(v___x_1378_, 3, v_l_1227_);
lean_ctor_set(v___x_1378_, 2, v_v_1226_);
lean_ctor_set(v___x_1378_, 1, v_k_1225_);
lean_ctor_set(v___x_1378_, 0, v___x_1433_);
v___x_1435_ = v___x_1378_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1433_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_k_1225_);
lean_ctor_set(v_reuseFailAlloc_1439_, 2, v_v_1226_);
lean_ctor_set(v_reuseFailAlloc_1439_, 3, v_l_1227_);
lean_ctor_set(v_reuseFailAlloc_1439_, 4, v_l_1400_);
v___x_1435_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_nat_add(v___x_1234_, v_size_1384_);
if (lean_obj_tag(v_r_1401_) == 0)
{
lean_object* v_size_1437_; 
v_size_1437_ = lean_ctor_get(v_r_1401_, 0);
lean_inc(v_size_1437_);
v___y_1411_ = v___x_1435_;
v___y_1412_ = v___x_1436_;
v___y_1413_ = v_size_1437_;
goto v___jp_1410_;
}
else
{
lean_object* v___x_1438_; 
v___x_1438_ = lean_unsigned_to_nat(0u);
v___y_1411_ = v___x_1435_;
v___y_1412_ = v___x_1436_;
v___y_1413_ = v___x_1438_;
goto v___jp_1410_;
}
}
}
}
}
else
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1453_; 
v___x_1448_ = lean_nat_add(v___x_1234_, v_size_1224_);
lean_dec(v_size_1224_);
v___x_1449_ = lean_nat_add(v___x_1448_, v_size_1384_);
lean_dec(v___x_1448_);
v___x_1450_ = lean_nat_add(v___x_1234_, v_size_1384_);
v___x_1451_ = lean_nat_add(v___x_1450_, v_size_1397_);
lean_dec(v___x_1450_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_tree_1381_);
lean_ctor_set(v___x_1378_, 3, v_r_1228_);
lean_ctor_set(v___x_1378_, 2, v_v_1383_);
lean_ctor_set(v___x_1378_, 1, v_k_1382_);
lean_ctor_set(v___x_1378_, 0, v___x_1451_);
v___x_1453_ = v___x_1378_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v___x_1451_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_k_1382_);
lean_ctor_set(v_reuseFailAlloc_1457_, 2, v_v_1383_);
lean_ctor_set(v_reuseFailAlloc_1457_, 3, v_r_1228_);
lean_ctor_set(v_reuseFailAlloc_1457_, 4, v_tree_1381_);
v___x_1453_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1455_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1453_);
lean_ctor_set(v___x_1394_, 0, v___x_1449_);
v___x_1455_ = v___x_1394_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1449_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_k_1225_);
lean_ctor_set(v_reuseFailAlloc_1456_, 2, v_v_1226_);
lean_ctor_set(v_reuseFailAlloc_1456_, 3, v_l_1227_);
lean_ctor_set(v_reuseFailAlloc_1456_, 4, v___x_1453_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_1227_) == 0)
{
lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1487_; 
lean_inc_ref(v_l_1227_);
lean_inc(v_v_1226_);
lean_inc(v_k_1225_);
lean_inc(v_size_1224_);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; lean_object* v_unused_1489_; lean_object* v_unused_1490_; lean_object* v_unused_1491_; lean_object* v_unused_1492_; 
v_unused_1488_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1488_);
v_unused_1489_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1489_);
v_unused_1490_ = lean_ctor_get(v_l_1053_, 2);
lean_dec(v_unused_1490_);
v_unused_1491_ = lean_ctor_get(v_l_1053_, 1);
lean_dec(v_unused_1491_);
v_unused_1492_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1492_);
v___x_1465_ = v_l_1053_;
v_isShared_1466_ = v_isSharedCheck_1487_;
goto v_resetjp_1464_;
}
else
{
lean_dec(v_l_1053_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1487_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
if (lean_obj_tag(v_r_1228_) == 0)
{
lean_object* v_k_1467_; lean_object* v_v_1468_; lean_object* v_size_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1473_; 
v_k_1467_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_k_1467_);
v_v_1468_ = lean_ctor_get(v___x_1380_, 1);
lean_inc(v_v_1468_);
lean_dec_ref(v___x_1380_);
v_size_1469_ = lean_ctor_get(v_r_1228_, 0);
v___x_1470_ = lean_nat_add(v___x_1234_, v_size_1224_);
lean_dec(v_size_1224_);
v___x_1471_ = lean_nat_add(v___x_1234_, v_size_1469_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_tree_1381_);
lean_ctor_set(v___x_1378_, 3, v_r_1228_);
lean_ctor_set(v___x_1378_, 2, v_v_1468_);
lean_ctor_set(v___x_1378_, 1, v_k_1467_);
lean_ctor_set(v___x_1378_, 0, v___x_1471_);
v___x_1473_ = v___x_1378_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1471_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v_k_1467_);
lean_ctor_set(v_reuseFailAlloc_1477_, 2, v_v_1468_);
lean_ctor_set(v_reuseFailAlloc_1477_, 3, v_r_1228_);
lean_ctor_set(v_reuseFailAlloc_1477_, 4, v_tree_1381_);
v___x_1473_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1475_; 
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 4, v___x_1473_);
lean_ctor_set(v___x_1465_, 0, v___x_1470_);
v___x_1475_ = v___x_1465_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v_k_1225_);
lean_ctor_set(v_reuseFailAlloc_1476_, 2, v_v_1226_);
lean_ctor_set(v_reuseFailAlloc_1476_, 3, v_l_1227_);
lean_ctor_set(v_reuseFailAlloc_1476_, 4, v___x_1473_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
else
{
lean_object* v_k_1478_; lean_object* v_v_1479_; lean_object* v___x_1480_; lean_object* v___x_1482_; 
lean_dec(v_size_1224_);
v_k_1478_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_k_1478_);
v_v_1479_ = lean_ctor_get(v___x_1380_, 1);
lean_inc(v_v_1479_);
lean_dec_ref(v___x_1380_);
v___x_1480_ = lean_unsigned_to_nat(3u);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_r_1228_);
lean_ctor_set(v___x_1378_, 3, v_r_1228_);
lean_ctor_set(v___x_1378_, 2, v_v_1479_);
lean_ctor_set(v___x_1378_, 1, v_k_1478_);
lean_ctor_set(v___x_1378_, 0, v___x_1234_);
v___x_1482_ = v___x_1378_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_k_1478_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v_v_1479_);
lean_ctor_set(v_reuseFailAlloc_1486_, 3, v_r_1228_);
lean_ctor_set(v_reuseFailAlloc_1486_, 4, v_r_1228_);
v___x_1482_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
lean_object* v___x_1484_; 
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 4, v___x_1482_);
lean_ctor_set(v___x_1465_, 0, v___x_1480_);
v___x_1484_ = v___x_1465_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v___x_1480_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v_k_1225_);
lean_ctor_set(v_reuseFailAlloc_1485_, 2, v_v_1226_);
lean_ctor_set(v_reuseFailAlloc_1485_, 3, v_l_1227_);
lean_ctor_set(v_reuseFailAlloc_1485_, 4, v___x_1482_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1228_) == 0)
{
lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1517_; 
lean_inc(v_l_1227_);
lean_inc(v_v_1226_);
lean_inc(v_k_1225_);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_l_1053_);
if (v_isSharedCheck_1517_ == 0)
{
lean_object* v_unused_1518_; lean_object* v_unused_1519_; lean_object* v_unused_1520_; lean_object* v_unused_1521_; lean_object* v_unused_1522_; 
v_unused_1518_ = lean_ctor_get(v_l_1053_, 4);
lean_dec(v_unused_1518_);
v_unused_1519_ = lean_ctor_get(v_l_1053_, 3);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_l_1053_, 2);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_l_1053_, 1);
lean_dec(v_unused_1521_);
v_unused_1522_ = lean_ctor_get(v_l_1053_, 0);
lean_dec(v_unused_1522_);
v___x_1494_ = v_l_1053_;
v_isShared_1495_ = v_isSharedCheck_1517_;
goto v_resetjp_1493_;
}
else
{
lean_dec(v_l_1053_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1517_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v_k_1496_; lean_object* v_v_1497_; lean_object* v_k_1498_; lean_object* v_v_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1513_; 
v_k_1496_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_k_1496_);
v_v_1497_ = lean_ctor_get(v___x_1380_, 1);
lean_inc(v_v_1497_);
lean_dec_ref(v___x_1380_);
v_k_1498_ = lean_ctor_get(v_r_1228_, 1);
v_v_1499_ = lean_ctor_get(v_r_1228_, 2);
v_isSharedCheck_1513_ = !lean_is_exclusive(v_r_1228_);
if (v_isSharedCheck_1513_ == 0)
{
lean_object* v_unused_1514_; lean_object* v_unused_1515_; lean_object* v_unused_1516_; 
v_unused_1514_ = lean_ctor_get(v_r_1228_, 4);
lean_dec(v_unused_1514_);
v_unused_1515_ = lean_ctor_get(v_r_1228_, 3);
lean_dec(v_unused_1515_);
v_unused_1516_ = lean_ctor_get(v_r_1228_, 0);
lean_dec(v_unused_1516_);
v___x_1501_ = v_r_1228_;
v_isShared_1502_ = v_isSharedCheck_1513_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_v_1499_);
lean_inc(v_k_1498_);
lean_dec(v_r_1228_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1513_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1503_; lean_object* v___x_1505_; 
v___x_1503_ = lean_unsigned_to_nat(3u);
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 4, v_l_1227_);
lean_ctor_set(v___x_1501_, 3, v_l_1227_);
lean_ctor_set(v___x_1501_, 2, v_v_1226_);
lean_ctor_set(v___x_1501_, 1, v_k_1225_);
lean_ctor_set(v___x_1501_, 0, v___x_1234_);
v___x_1505_ = v___x_1501_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1512_; 
v_reuseFailAlloc_1512_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1512_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1512_, 1, v_k_1225_);
lean_ctor_set(v_reuseFailAlloc_1512_, 2, v_v_1226_);
lean_ctor_set(v_reuseFailAlloc_1512_, 3, v_l_1227_);
lean_ctor_set(v_reuseFailAlloc_1512_, 4, v_l_1227_);
v___x_1505_ = v_reuseFailAlloc_1512_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1507_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_l_1227_);
lean_ctor_set(v___x_1378_, 3, v_l_1227_);
lean_ctor_set(v___x_1378_, 2, v_v_1497_);
lean_ctor_set(v___x_1378_, 1, v_k_1496_);
lean_ctor_set(v___x_1378_, 0, v___x_1234_);
v___x_1507_ = v___x_1378_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_k_1496_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v_v_1497_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_l_1227_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_l_1227_);
v___x_1507_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
lean_object* v___x_1509_; 
if (v_isShared_1495_ == 0)
{
lean_ctor_set(v___x_1494_, 4, v___x_1507_);
lean_ctor_set(v___x_1494_, 3, v___x_1505_);
lean_ctor_set(v___x_1494_, 2, v_v_1499_);
lean_ctor_set(v___x_1494_, 1, v_k_1498_);
lean_ctor_set(v___x_1494_, 0, v___x_1503_);
v___x_1509_ = v___x_1494_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_k_1498_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_v_1499_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v___x_1505_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v___x_1507_);
v___x_1509_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
return v___x_1509_;
}
}
}
}
}
}
else
{
lean_object* v_k_1523_; lean_object* v_v_1524_; lean_object* v___x_1525_; lean_object* v___x_1527_; 
v_k_1523_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_k_1523_);
v_v_1524_ = lean_ctor_get(v___x_1380_, 1);
lean_inc(v_v_1524_);
lean_dec_ref(v___x_1380_);
v___x_1525_ = lean_unsigned_to_nat(2u);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_r_1228_);
lean_ctor_set(v___x_1378_, 3, v_l_1053_);
lean_ctor_set(v___x_1378_, 2, v_v_1524_);
lean_ctor_set(v___x_1378_, 1, v_k_1523_);
lean_ctor_set(v___x_1378_, 0, v___x_1525_);
v___x_1527_ = v___x_1378_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v___x_1525_);
lean_ctor_set(v_reuseFailAlloc_1528_, 1, v_k_1523_);
lean_ctor_set(v_reuseFailAlloc_1528_, 2, v_v_1524_);
lean_ctor_set(v_reuseFailAlloc_1528_, 3, v_l_1053_);
lean_ctor_set(v_reuseFailAlloc_1528_, 4, v_r_1228_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
return v___x_1527_;
}
}
}
}
}
}
}
else
{
return v_l_1053_;
}
}
else
{
return v_r_1054_;
}
}
}
else
{
lean_object* v_impl_1535_; lean_object* v___x_1536_; 
v_impl_1535_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1049_, v_l_1053_);
v___x_1536_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1535_) == 0)
{
if (lean_obj_tag(v_r_1054_) == 0)
{
lean_object* v_size_1537_; lean_object* v_size_1538_; lean_object* v_k_1539_; lean_object* v_v_1540_; lean_object* v_l_1541_; lean_object* v_r_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; uint8_t v___x_1545_; 
v_size_1537_ = lean_ctor_get(v_impl_1535_, 0);
v_size_1538_ = lean_ctor_get(v_r_1054_, 0);
v_k_1539_ = lean_ctor_get(v_r_1054_, 1);
v_v_1540_ = lean_ctor_get(v_r_1054_, 2);
v_l_1541_ = lean_ctor_get(v_r_1054_, 3);
lean_inc(v_l_1541_);
v_r_1542_ = lean_ctor_get(v_r_1054_, 4);
v___x_1543_ = lean_unsigned_to_nat(3u);
v___x_1544_ = lean_nat_mul(v___x_1543_, v_size_1537_);
v___x_1545_ = lean_nat_dec_lt(v___x_1544_, v_size_1538_);
lean_dec(v___x_1544_);
if (v___x_1545_ == 0)
{
lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1549_; 
lean_dec(v_l_1541_);
v___x_1546_ = lean_nat_add(v___x_1536_, v_size_1537_);
v___x_1547_ = lean_nat_add(v___x_1546_, v_size_1538_);
lean_dec(v___x_1546_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 3, v_impl_1535_);
lean_ctor_set(v___x_1056_, 0, v___x_1547_);
v___x_1549_ = v___x_1056_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1547_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1550_, 3, v_impl_1535_);
lean_ctor_set(v_reuseFailAlloc_1550_, 4, v_r_1054_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
else
{
lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1614_; 
lean_inc(v_r_1542_);
lean_inc(v_v_1540_);
lean_inc(v_k_1539_);
lean_inc(v_size_1538_);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1614_ == 0)
{
lean_object* v_unused_1615_; lean_object* v_unused_1616_; lean_object* v_unused_1617_; lean_object* v_unused_1618_; lean_object* v_unused_1619_; 
v_unused_1615_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1615_);
v_unused_1616_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1616_);
v_unused_1617_ = lean_ctor_get(v_r_1054_, 2);
lean_dec(v_unused_1617_);
v_unused_1618_ = lean_ctor_get(v_r_1054_, 1);
lean_dec(v_unused_1618_);
v_unused_1619_ = lean_ctor_get(v_r_1054_, 0);
lean_dec(v_unused_1619_);
v___x_1552_ = v_r_1054_;
v_isShared_1553_ = v_isSharedCheck_1614_;
goto v_resetjp_1551_;
}
else
{
lean_dec(v_r_1054_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1614_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v_size_1554_; lean_object* v_k_1555_; lean_object* v_v_1556_; lean_object* v_l_1557_; lean_object* v_r_1558_; lean_object* v_size_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; uint8_t v___x_1562_; 
v_size_1554_ = lean_ctor_get(v_l_1541_, 0);
v_k_1555_ = lean_ctor_get(v_l_1541_, 1);
v_v_1556_ = lean_ctor_get(v_l_1541_, 2);
v_l_1557_ = lean_ctor_get(v_l_1541_, 3);
v_r_1558_ = lean_ctor_get(v_l_1541_, 4);
v_size_1559_ = lean_ctor_get(v_r_1542_, 0);
v___x_1560_ = lean_unsigned_to_nat(2u);
v___x_1561_ = lean_nat_mul(v___x_1560_, v_size_1559_);
v___x_1562_ = lean_nat_dec_lt(v_size_1554_, v___x_1561_);
lean_dec(v___x_1561_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1590_; 
lean_inc(v_r_1558_);
lean_inc(v_l_1557_);
lean_inc(v_v_1556_);
lean_inc(v_k_1555_);
v_isSharedCheck_1590_ = !lean_is_exclusive(v_l_1541_);
if (v_isSharedCheck_1590_ == 0)
{
lean_object* v_unused_1591_; lean_object* v_unused_1592_; lean_object* v_unused_1593_; lean_object* v_unused_1594_; lean_object* v_unused_1595_; 
v_unused_1591_ = lean_ctor_get(v_l_1541_, 4);
lean_dec(v_unused_1591_);
v_unused_1592_ = lean_ctor_get(v_l_1541_, 3);
lean_dec(v_unused_1592_);
v_unused_1593_ = lean_ctor_get(v_l_1541_, 2);
lean_dec(v_unused_1593_);
v_unused_1594_ = lean_ctor_get(v_l_1541_, 1);
lean_dec(v_unused_1594_);
v_unused_1595_ = lean_ctor_get(v_l_1541_, 0);
lean_dec(v_unused_1595_);
v___x_1564_ = v_l_1541_;
v_isShared_1565_ = v_isSharedCheck_1590_;
goto v_resetjp_1563_;
}
else
{
lean_dec(v_l_1541_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1590_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1580_; 
v___x_1566_ = lean_nat_add(v___x_1536_, v_size_1537_);
v___x_1567_ = lean_nat_add(v___x_1566_, v_size_1538_);
lean_dec(v_size_1538_);
if (lean_obj_tag(v_l_1557_) == 0)
{
lean_object* v_size_1588_; 
v_size_1588_ = lean_ctor_get(v_l_1557_, 0);
lean_inc(v_size_1588_);
v___y_1580_ = v_size_1588_;
goto v___jp_1579_;
}
else
{
lean_object* v___x_1589_; 
v___x_1589_ = lean_unsigned_to_nat(0u);
v___y_1580_ = v___x_1589_;
goto v___jp_1579_;
}
v___jp_1568_:
{
lean_object* v___x_1572_; lean_object* v___x_1574_; 
v___x_1572_ = lean_nat_add(v___y_1569_, v___y_1571_);
lean_dec(v___y_1571_);
lean_dec(v___y_1569_);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 4, v_r_1542_);
lean_ctor_set(v___x_1564_, 3, v_r_1558_);
lean_ctor_set(v___x_1564_, 2, v_v_1540_);
lean_ctor_set(v___x_1564_, 1, v_k_1539_);
lean_ctor_set(v___x_1564_, 0, v___x_1572_);
v___x_1574_ = v___x_1564_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_k_1539_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_v_1540_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_r_1558_);
lean_ctor_set(v_reuseFailAlloc_1578_, 4, v_r_1542_);
v___x_1574_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1576_; 
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 4, v___x_1574_);
lean_ctor_set(v___x_1552_, 3, v___y_1570_);
lean_ctor_set(v___x_1552_, 2, v_v_1556_);
lean_ctor_set(v___x_1552_, 1, v_k_1555_);
lean_ctor_set(v___x_1552_, 0, v___x_1567_);
v___x_1576_ = v___x_1552_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1567_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_k_1555_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v_v_1556_);
lean_ctor_set(v_reuseFailAlloc_1577_, 3, v___y_1570_);
lean_ctor_set(v_reuseFailAlloc_1577_, 4, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
return v___x_1576_;
}
}
}
v___jp_1579_:
{
lean_object* v___x_1581_; lean_object* v___x_1583_; 
v___x_1581_ = lean_nat_add(v___x_1566_, v___y_1580_);
lean_dec(v___y_1580_);
lean_dec(v___x_1566_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_l_1557_);
lean_ctor_set(v___x_1056_, 3, v_impl_1535_);
lean_ctor_set(v___x_1056_, 0, v___x_1581_);
v___x_1583_ = v___x_1056_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1587_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1587_, 3, v_impl_1535_);
lean_ctor_set(v_reuseFailAlloc_1587_, 4, v_l_1557_);
v___x_1583_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
lean_object* v___x_1584_; 
v___x_1584_ = lean_nat_add(v___x_1536_, v_size_1559_);
if (lean_obj_tag(v_r_1558_) == 0)
{
lean_object* v_size_1585_; 
v_size_1585_ = lean_ctor_get(v_r_1558_, 0);
lean_inc(v_size_1585_);
v___y_1569_ = v___x_1584_;
v___y_1570_ = v___x_1583_;
v___y_1571_ = v_size_1585_;
goto v___jp_1568_;
}
else
{
lean_object* v___x_1586_; 
v___x_1586_ = lean_unsigned_to_nat(0u);
v___y_1569_ = v___x_1584_;
v___y_1570_ = v___x_1583_;
v___y_1571_ = v___x_1586_;
goto v___jp_1568_;
}
}
}
}
}
else
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1600_; 
lean_del_object(v___x_1056_);
v___x_1596_ = lean_nat_add(v___x_1536_, v_size_1537_);
v___x_1597_ = lean_nat_add(v___x_1596_, v_size_1538_);
lean_dec(v_size_1538_);
v___x_1598_ = lean_nat_add(v___x_1596_, v_size_1554_);
lean_dec(v___x_1596_);
lean_inc_ref(v_impl_1535_);
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 4, v_l_1541_);
lean_ctor_set(v___x_1552_, 3, v_impl_1535_);
lean_ctor_set(v___x_1552_, 2, v_v_1052_);
lean_ctor_set(v___x_1552_, 1, v_k_1051_);
lean_ctor_set(v___x_1552_, 0, v___x_1598_);
v___x_1600_ = v___x_1552_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v___x_1598_);
lean_ctor_set(v_reuseFailAlloc_1613_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1613_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1613_, 3, v_impl_1535_);
lean_ctor_set(v_reuseFailAlloc_1613_, 4, v_l_1541_);
v___x_1600_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1607_; 
v_isSharedCheck_1607_ = !lean_is_exclusive(v_impl_1535_);
if (v_isSharedCheck_1607_ == 0)
{
lean_object* v_unused_1608_; lean_object* v_unused_1609_; lean_object* v_unused_1610_; lean_object* v_unused_1611_; lean_object* v_unused_1612_; 
v_unused_1608_ = lean_ctor_get(v_impl_1535_, 4);
lean_dec(v_unused_1608_);
v_unused_1609_ = lean_ctor_get(v_impl_1535_, 3);
lean_dec(v_unused_1609_);
v_unused_1610_ = lean_ctor_get(v_impl_1535_, 2);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_impl_1535_, 1);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_impl_1535_, 0);
lean_dec(v_unused_1612_);
v___x_1602_ = v_impl_1535_;
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
else
{
lean_dec(v_impl_1535_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1605_; 
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 4, v_r_1542_);
lean_ctor_set(v___x_1602_, 3, v___x_1600_);
lean_ctor_set(v___x_1602_, 2, v_v_1540_);
lean_ctor_set(v___x_1602_, 1, v_k_1539_);
lean_ctor_set(v___x_1602_, 0, v___x_1597_);
v___x_1605_ = v___x_1602_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1597_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_k_1539_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v_v_1540_);
lean_ctor_set(v_reuseFailAlloc_1606_, 3, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1606_, 4, v_r_1542_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1620_; lean_object* v___x_1621_; lean_object* v___x_1623_; 
v_size_1620_ = lean_ctor_get(v_impl_1535_, 0);
v___x_1621_ = lean_nat_add(v___x_1536_, v_size_1620_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 3, v_impl_1535_);
lean_ctor_set(v___x_1056_, 0, v___x_1621_);
v___x_1623_ = v___x_1056_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1624_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1624_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1624_, 3, v_impl_1535_);
lean_ctor_set(v_reuseFailAlloc_1624_, 4, v_r_1054_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
else
{
if (lean_obj_tag(v_r_1054_) == 0)
{
lean_object* v_l_1625_; 
v_l_1625_ = lean_ctor_get(v_r_1054_, 3);
lean_inc(v_l_1625_);
if (lean_obj_tag(v_l_1625_) == 0)
{
lean_object* v_r_1626_; 
v_r_1626_ = lean_ctor_get(v_r_1054_, 4);
lean_inc(v_r_1626_);
if (lean_obj_tag(v_r_1626_) == 0)
{
lean_object* v_size_1627_; lean_object* v_k_1628_; lean_object* v_v_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1642_; 
v_size_1627_ = lean_ctor_get(v_r_1054_, 0);
v_k_1628_ = lean_ctor_get(v_r_1054_, 1);
v_v_1629_ = lean_ctor_get(v_r_1054_, 2);
v_isSharedCheck_1642_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1642_ == 0)
{
lean_object* v_unused_1643_; lean_object* v_unused_1644_; 
v_unused_1643_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1643_);
v_unused_1644_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1644_);
v___x_1631_ = v_r_1054_;
v_isShared_1632_ = v_isSharedCheck_1642_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_v_1629_);
lean_inc(v_k_1628_);
lean_inc(v_size_1627_);
lean_dec(v_r_1054_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1642_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
lean_object* v_size_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1637_; 
v_size_1633_ = lean_ctor_get(v_l_1625_, 0);
v___x_1634_ = lean_nat_add(v___x_1536_, v_size_1627_);
lean_dec(v_size_1627_);
v___x_1635_ = lean_nat_add(v___x_1536_, v_size_1633_);
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 4, v_l_1625_);
lean_ctor_set(v___x_1631_, 3, v_impl_1535_);
lean_ctor_set(v___x_1631_, 2, v_v_1052_);
lean_ctor_set(v___x_1631_, 1, v_k_1051_);
lean_ctor_set(v___x_1631_, 0, v___x_1635_);
v___x_1637_ = v___x_1631_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1635_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1641_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1641_, 3, v_impl_1535_);
lean_ctor_set(v_reuseFailAlloc_1641_, 4, v_l_1625_);
v___x_1637_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1639_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_r_1626_);
lean_ctor_set(v___x_1056_, 3, v___x_1637_);
lean_ctor_set(v___x_1056_, 2, v_v_1629_);
lean_ctor_set(v___x_1056_, 1, v_k_1628_);
lean_ctor_set(v___x_1056_, 0, v___x_1634_);
v___x_1639_ = v___x_1056_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1640_, 1, v_k_1628_);
lean_ctor_set(v_reuseFailAlloc_1640_, 2, v_v_1629_);
lean_ctor_set(v_reuseFailAlloc_1640_, 3, v___x_1637_);
lean_ctor_set(v_reuseFailAlloc_1640_, 4, v_r_1626_);
v___x_1639_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
return v___x_1639_;
}
}
}
}
else
{
lean_object* v_k_1645_; lean_object* v_v_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1669_; 
v_k_1645_ = lean_ctor_get(v_r_1054_, 1);
v_v_1646_ = lean_ctor_get(v_r_1054_, 2);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1669_ == 0)
{
lean_object* v_unused_1670_; lean_object* v_unused_1671_; lean_object* v_unused_1672_; 
v_unused_1670_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1670_);
v_unused_1671_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1671_);
v_unused_1672_ = lean_ctor_get(v_r_1054_, 0);
lean_dec(v_unused_1672_);
v___x_1648_ = v_r_1054_;
v_isShared_1649_ = v_isSharedCheck_1669_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_v_1646_);
lean_inc(v_k_1645_);
lean_dec(v_r_1054_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1669_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v_k_1650_; lean_object* v_v_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1665_; 
v_k_1650_ = lean_ctor_get(v_l_1625_, 1);
v_v_1651_ = lean_ctor_get(v_l_1625_, 2);
v_isSharedCheck_1665_ = !lean_is_exclusive(v_l_1625_);
if (v_isSharedCheck_1665_ == 0)
{
lean_object* v_unused_1666_; lean_object* v_unused_1667_; lean_object* v_unused_1668_; 
v_unused_1666_ = lean_ctor_get(v_l_1625_, 4);
lean_dec(v_unused_1666_);
v_unused_1667_ = lean_ctor_get(v_l_1625_, 3);
lean_dec(v_unused_1667_);
v_unused_1668_ = lean_ctor_get(v_l_1625_, 0);
lean_dec(v_unused_1668_);
v___x_1653_ = v_l_1625_;
v_isShared_1654_ = v_isSharedCheck_1665_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_v_1651_);
lean_inc(v_k_1650_);
lean_dec(v_l_1625_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1665_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1655_; lean_object* v___x_1657_; 
v___x_1655_ = lean_unsigned_to_nat(3u);
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 4, v_r_1626_);
lean_ctor_set(v___x_1653_, 3, v_r_1626_);
lean_ctor_set(v___x_1653_, 2, v_v_1052_);
lean_ctor_set(v___x_1653_, 1, v_k_1051_);
lean_ctor_set(v___x_1653_, 0, v___x_1536_);
v___x_1657_ = v___x_1653_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v___x_1536_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1664_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1664_, 3, v_r_1626_);
lean_ctor_set(v_reuseFailAlloc_1664_, 4, v_r_1626_);
v___x_1657_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1659_; 
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 3, v_r_1626_);
lean_ctor_set(v___x_1648_, 0, v___x_1536_);
v___x_1659_ = v___x_1648_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1536_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v_k_1645_);
lean_ctor_set(v_reuseFailAlloc_1663_, 2, v_v_1646_);
lean_ctor_set(v_reuseFailAlloc_1663_, 3, v_r_1626_);
lean_ctor_set(v_reuseFailAlloc_1663_, 4, v_r_1626_);
v___x_1659_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v___x_1659_);
lean_ctor_set(v___x_1056_, 3, v___x_1657_);
lean_ctor_set(v___x_1056_, 2, v_v_1651_);
lean_ctor_set(v___x_1056_, 1, v_k_1650_);
lean_ctor_set(v___x_1056_, 0, v___x_1655_);
v___x_1661_ = v___x_1056_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1655_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_k_1650_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v_v_1651_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1662_, 4, v___x_1659_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1673_; 
v_r_1673_ = lean_ctor_get(v_r_1054_, 4);
lean_inc(v_r_1673_);
if (lean_obj_tag(v_r_1673_) == 0)
{
lean_object* v_k_1674_; lean_object* v_v_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1686_; 
v_k_1674_ = lean_ctor_get(v_r_1054_, 1);
v_v_1675_ = lean_ctor_get(v_r_1054_, 2);
v_isSharedCheck_1686_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1686_ == 0)
{
lean_object* v_unused_1687_; lean_object* v_unused_1688_; lean_object* v_unused_1689_; 
v_unused_1687_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1687_);
v_unused_1688_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1688_);
v_unused_1689_ = lean_ctor_get(v_r_1054_, 0);
lean_dec(v_unused_1689_);
v___x_1677_ = v_r_1054_;
v_isShared_1678_ = v_isSharedCheck_1686_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_v_1675_);
lean_inc(v_k_1674_);
lean_dec(v_r_1054_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1686_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1679_; lean_object* v___x_1681_; 
v___x_1679_ = lean_unsigned_to_nat(3u);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 4, v_l_1625_);
lean_ctor_set(v___x_1677_, 2, v_v_1052_);
lean_ctor_set(v___x_1677_, 1, v_k_1051_);
lean_ctor_set(v___x_1677_, 0, v___x_1536_);
v___x_1681_ = v___x_1677_;
goto v_reusejp_1680_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v___x_1536_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1685_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1685_, 3, v_l_1625_);
lean_ctor_set(v_reuseFailAlloc_1685_, 4, v_l_1625_);
v___x_1681_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1680_;
}
v_reusejp_1680_:
{
lean_object* v___x_1683_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v_r_1673_);
lean_ctor_set(v___x_1056_, 3, v___x_1681_);
lean_ctor_set(v___x_1056_, 2, v_v_1675_);
lean_ctor_set(v___x_1056_, 1, v_k_1674_);
lean_ctor_set(v___x_1056_, 0, v___x_1679_);
v___x_1683_ = v___x_1056_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v___x_1679_);
lean_ctor_set(v_reuseFailAlloc_1684_, 1, v_k_1674_);
lean_ctor_set(v_reuseFailAlloc_1684_, 2, v_v_1675_);
lean_ctor_set(v_reuseFailAlloc_1684_, 3, v___x_1681_);
lean_ctor_set(v_reuseFailAlloc_1684_, 4, v_r_1673_);
v___x_1683_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
return v___x_1683_;
}
}
}
}
else
{
lean_object* v_size_1690_; lean_object* v_k_1691_; lean_object* v_v_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1703_; 
v_size_1690_ = lean_ctor_get(v_r_1054_, 0);
v_k_1691_ = lean_ctor_get(v_r_1054_, 1);
v_v_1692_ = lean_ctor_get(v_r_1054_, 2);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_r_1054_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; lean_object* v_unused_1705_; 
v_unused_1704_ = lean_ctor_get(v_r_1054_, 4);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_r_1054_, 3);
lean_dec(v_unused_1705_);
v___x_1694_ = v_r_1054_;
v_isShared_1695_ = v_isSharedCheck_1703_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_v_1692_);
lean_inc(v_k_1691_);
lean_inc(v_size_1690_);
lean_dec(v_r_1054_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1703_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1697_; 
if (v_isShared_1695_ == 0)
{
lean_ctor_set(v___x_1694_, 3, v_r_1673_);
v___x_1697_ = v___x_1694_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_size_1690_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_k_1691_);
lean_ctor_set(v_reuseFailAlloc_1702_, 2, v_v_1692_);
lean_ctor_set(v_reuseFailAlloc_1702_, 3, v_r_1673_);
lean_ctor_set(v_reuseFailAlloc_1702_, 4, v_r_1673_);
v___x_1697_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
lean_object* v___x_1698_; lean_object* v___x_1700_; 
v___x_1698_ = lean_unsigned_to_nat(2u);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 4, v___x_1697_);
lean_ctor_set(v___x_1056_, 3, v_r_1673_);
lean_ctor_set(v___x_1056_, 0, v___x_1698_);
v___x_1700_ = v___x_1056_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1698_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v_r_1673_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v___x_1697_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
}
}
}
else
{
lean_object* v___x_1707_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 3, v_r_1054_);
lean_ctor_set(v___x_1056_, 0, v___x_1536_);
v___x_1707_ = v___x_1056_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v___x_1536_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v_k_1051_);
lean_ctor_set(v_reuseFailAlloc_1708_, 2, v_v_1052_);
lean_ctor_set(v_reuseFailAlloc_1708_, 3, v_r_1054_);
lean_ctor_set(v_reuseFailAlloc_1708_, 4, v_r_1054_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
}
}
}
else
{
return v_t_1050_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg___boxed(lean_object* v_k_1711_, lean_object* v_t_1712_){
_start:
{
lean_object* v_res_1713_; 
v_res_1713_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1711_, v_t_1712_);
lean_dec(v_k_1711_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(lean_object* v_init_1714_, lean_object* v_x_1715_){
_start:
{
if (lean_obj_tag(v_x_1715_) == 0)
{
lean_object* v_v_1716_; lean_object* v_l_1717_; lean_object* v_r_1718_; lean_object* v___x_1719_; lean_object* v_ordered_1720_; lean_object* v_index_1721_; lean_object* v_lin_1722_; lean_object* v_k_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v_i_1727_; lean_object* v___x_1728_; 
v_v_1716_ = lean_ctor_get(v_x_1715_, 2);
lean_inc(v_v_1716_);
v_l_1717_ = lean_ctor_get(v_x_1715_, 3);
lean_inc(v_l_1717_);
v_r_1718_ = lean_ctor_get(v_x_1715_, 4);
lean_inc(v_r_1718_);
lean_dec_ref_known(v_x_1715_, 5);
v___x_1719_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_init_1714_, v_r_1718_);
v_ordered_1720_ = lean_ctor_get(v___x_1719_, 0);
v_index_1721_ = lean_ctor_get(v___x_1719_, 1);
v_lin_1722_ = lean_ctor_get(v_v_1716_, 0);
v_k_1723_ = lean_ctor_get(v_v_1716_, 1);
v___x_1724_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0, &l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3___closed__0);
v___x_1725_ = l_Std_DTreeMap_Internal_Impl_minKeyD___redArg(v_ordered_1720_, v___x_1724_);
v___x_1726_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__0);
v_i_1727_ = lean_int_sub(v___x_1725_, v___x_1726_);
lean_dec(v___x_1725_);
lean_inc_ref(v___x_1719_);
v___x_1728_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v___x_1719_, v_lin_1722_);
if (lean_obj_tag(v___x_1728_) == 1)
{
lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1745_; 
lean_inc_ref(v_index_1721_);
lean_inc(v_ordered_1720_);
v_isSharedCheck_1745_ = !lean_is_exclusive(v___x_1719_);
if (v_isSharedCheck_1745_ == 0)
{
lean_object* v_unused_1746_; lean_object* v_unused_1747_; 
v_unused_1746_ = lean_ctor_get(v___x_1719_, 1);
lean_dec(v_unused_1746_);
v_unused_1747_ = lean_ctor_get(v___x_1719_, 0);
lean_dec(v_unused_1747_);
v___x_1730_ = v___x_1719_;
v_isShared_1731_ = v_isSharedCheck_1745_;
goto v_resetjp_1729_;
}
else
{
lean_dec(v___x_1719_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1745_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v_val_1732_; lean_object* v_snd_1733_; lean_object* v_fst_1734_; lean_object* v_k_1735_; lean_object* v___x_1736_; lean_object* v___x_1738_; 
v_val_1732_ = lean_ctor_get(v___x_1728_, 0);
lean_inc(v_val_1732_);
lean_dec_ref_known(v___x_1728_, 1);
v_snd_1733_ = lean_ctor_get(v_val_1732_, 1);
lean_inc(v_snd_1733_);
v_fst_1734_ = lean_ctor_get(v_val_1732_, 0);
lean_inc(v_fst_1734_);
lean_dec(v_val_1732_);
v_k_1735_ = lean_ctor_get(v_snd_1733_, 1);
v___x_1736_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_fst_1734_, v_ordered_1720_);
lean_dec(v_fst_1734_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set(v___x_1730_, 0, v___x_1736_);
v___x_1738_ = v___x_1730_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1736_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v_index_1721_);
v___x_1738_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
uint8_t v___x_1739_; 
v___x_1739_ = lean_int_dec_lt(v_k_1723_, v_k_1735_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1740_; 
lean_dec(v_snd_1733_);
v___x_1740_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1738_, v_i_1727_, v_v_1716_);
v_init_1714_ = v___x_1740_;
v_x_1715_ = v_l_1717_;
goto _start;
}
else
{
lean_object* v___x_1742_; 
lean_dec(v_v_1716_);
v___x_1742_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1738_, v_i_1727_, v_snd_1733_);
v_init_1714_ = v___x_1742_;
v_x_1715_ = v_l_1717_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1748_; 
lean_dec(v___x_1728_);
v___x_1748_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v___x_1719_, v_i_1727_, v_v_1716_);
v_init_1714_ = v___x_1748_;
v_x_1715_ = v_l_1717_;
goto _start;
}
}
else
{
return v_init_1714_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds(lean_object* v_as_1750_, lean_object* v_bs_1751_){
_start:
{
lean_object* v_ordered_1752_; 
v_ordered_1752_ = lean_ctor_get(v_as_1750_, 0);
if (lean_obj_tag(v_ordered_1752_) == 0)
{
lean_object* v_ordered_1753_; 
v_ordered_1753_ = lean_ctor_get(v_bs_1751_, 0);
if (lean_obj_tag(v_ordered_1753_) == 0)
{
lean_object* v_size_1754_; lean_object* v_size_1755_; uint8_t v___x_1756_; 
v_size_1754_ = lean_ctor_get(v_ordered_1752_, 0);
v_size_1755_ = lean_ctor_get(v_ordered_1753_, 0);
v___x_1756_ = lean_nat_dec_le(v_size_1755_, v_size_1754_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1757_; 
lean_inc_ref(v_ordered_1752_);
lean_dec_ref(v_as_1750_);
v___x_1757_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__2(v_bs_1751_, v_ordered_1752_);
return v___x_1757_;
}
else
{
lean_object* v___x_1758_; 
lean_inc_ref(v_ordered_1753_);
lean_dec_ref(v_bs_1751_);
v___x_1758_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_as_1750_, v_ordered_1753_);
return v___x_1758_;
}
}
else
{
lean_dec_ref(v_bs_1751_);
return v_as_1750_;
}
}
else
{
lean_dec_ref(v_as_1750_);
return v_bs_1751_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(lean_object* v_00_u03b2_1759_, lean_object* v_k_1760_, lean_object* v_t_1761_, lean_object* v_h_1762_){
_start:
{
lean_object* v___x_1763_; 
v___x_1763_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___redArg(v_k_1760_, v_t_1761_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0___boxed(lean_object* v_00_u03b2_1764_, lean_object* v_k_1765_, lean_object* v_t_1766_, lean_object* v_h_1767_){
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__0(v_00_u03b2_1764_, v_k_1765_, v_t_1766_, v_h_1767_);
lean_dec(v_k_1765_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3(lean_object* v_init_1769_, lean_object* v_t_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_andBounds_spec__3_spec__3(v_init_1769_, v_t_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(lean_object* v_snd_1772_, lean_object* v_bs_1773_, lean_object* v_as_1774_, lean_object* v_init_1775_, lean_object* v_x_1776_){
_start:
{
if (lean_obj_tag(v_x_1776_) == 0)
{
lean_object* v_k_1777_; lean_object* v_v_1778_; lean_object* v_l_1779_; lean_object* v_r_1780_; lean_object* v___x_1781_; lean_object* v_a_1782_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v_lin_1788_; lean_object* v_k_1789_; lean_object* v___x_1790_; 
v_k_1777_ = lean_ctor_get(v_x_1776_, 1);
lean_inc(v_k_1777_);
v_v_1778_ = lean_ctor_get(v_x_1776_, 2);
lean_inc(v_v_1778_);
v_l_1779_ = lean_ctor_get(v_x_1776_, 3);
lean_inc(v_l_1779_);
v_r_1780_ = lean_ctor_get(v_x_1776_, 4);
lean_inc(v_r_1780_);
lean_dec_ref_known(v_x_1776_, 5);
lean_inc_ref_n(v_snd_1772_, 2);
v___x_1781_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1772_, v_bs_1773_, v_as_1774_, v_init_1775_, v_l_1779_);
v_a_1782_ = lean_ctor_get(v___x_1781_, 0);
lean_inc(v_a_1782_);
lean_dec_ref(v___x_1781_);
v_lin_1788_ = lean_ctor_get(v_v_1778_, 0);
v_k_1789_ = lean_ctor_get(v_v_1778_, 1);
v___x_1790_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_snd_1772_, v_lin_1788_);
if (lean_obj_tag(v___x_1790_) == 1)
{
lean_object* v_val_1791_; lean_object* v_fst_1792_; lean_object* v_snd_1793_; lean_object* v___y_1795_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1803_; lean_object* v_ordered_1807_; 
v_val_1791_ = lean_ctor_get(v___x_1790_, 0);
lean_inc(v_val_1791_);
lean_dec_ref_known(v___x_1790_, 1);
v_fst_1792_ = lean_ctor_get(v_val_1791_, 0);
lean_inc(v_fst_1792_);
v_snd_1793_ = lean_ctor_get(v_val_1791_, 1);
lean_inc(v_snd_1793_);
lean_dec(v_val_1791_);
v_ordered_1807_ = lean_ctor_get(v_as_1774_, 0);
if (lean_obj_tag(v_ordered_1807_) == 0)
{
lean_object* v_size_1808_; 
v_size_1808_ = lean_ctor_get(v_ordered_1807_, 0);
v___y_1803_ = v_size_1808_;
goto v___jp_1802_;
}
else
{
lean_object* v___x_1809_; 
v___x_1809_ = lean_unsigned_to_nat(0u);
v___y_1803_ = v___x_1809_;
goto v___jp_1802_;
}
v___jp_1794_:
{
lean_object* v_k_1796_; uint8_t v___x_1797_; 
v_k_1796_ = lean_ctor_get(v_snd_1793_, 1);
v___x_1797_ = lean_int_dec_le(v_k_1789_, v_k_1796_);
if (v___x_1797_ == 0)
{
lean_dec(v_v_1778_);
v___y_1784_ = v___y_1795_;
v___y_1785_ = v_snd_1793_;
goto v___jp_1783_;
}
else
{
lean_dec(v_snd_1793_);
v___y_1784_ = v___y_1795_;
v___y_1785_ = v_v_1778_;
goto v___jp_1783_;
}
}
v___jp_1798_:
{
uint8_t v___x_1801_; 
v___x_1801_ = lean_nat_dec_le(v___y_1799_, v___y_1800_);
if (v___x_1801_ == 0)
{
lean_dec(v_k_1777_);
v___y_1795_ = v_fst_1792_;
goto v___jp_1794_;
}
else
{
lean_dec(v_fst_1792_);
v___y_1795_ = v_k_1777_;
goto v___jp_1794_;
}
}
v___jp_1802_:
{
lean_object* v_ordered_1804_; 
v_ordered_1804_ = lean_ctor_get(v_bs_1773_, 0);
if (lean_obj_tag(v_ordered_1804_) == 0)
{
lean_object* v_size_1805_; 
v_size_1805_ = lean_ctor_get(v_ordered_1804_, 0);
v___y_1799_ = v___y_1803_;
v___y_1800_ = v_size_1805_;
goto v___jp_1798_;
}
else
{
lean_object* v___x_1806_; 
v___x_1806_ = lean_unsigned_to_nat(0u);
v___y_1799_ = v___y_1803_;
v___y_1800_ = v___x_1806_;
goto v___jp_1798_;
}
}
}
else
{
lean_dec(v___x_1790_);
lean_dec(v_v_1778_);
lean_dec(v_k_1777_);
v_init_1775_ = v_a_1782_;
v_x_1776_ = v_r_1780_;
goto _start;
}
v___jp_1783_:
{
lean_object* v___x_1786_; 
v___x_1786_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_insertAt(v_a_1782_, v___y_1784_, v___y_1785_);
v_init_1775_ = v___x_1786_;
v_x_1776_ = v_r_1780_;
goto _start;
}
}
else
{
lean_object* v___x_1811_; 
lean_dec_ref(v_snd_1772_);
v___x_1811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1811_, 0, v_init_1775_);
return v___x_1811_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0___boxed(lean_object* v_snd_1812_, lean_object* v_bs_1813_, lean_object* v_as_1814_, lean_object* v_init_1815_, lean_object* v_x_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1812_, v_bs_1813_, v_as_1814_, v_init_1815_, v_x_1816_);
lean_dec_ref(v_as_1814_);
lean_dec_ref(v_bs_1813_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds(lean_object* v_as_1818_, lean_object* v_bs_1819_){
_start:
{
lean_object* v_ordered_1821_; lean_object* v_snd_1822_; lean_object* v_ordered_1826_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1833_; 
v_ordered_1826_ = lean_ctor_get(v_as_1818_, 0);
if (lean_obj_tag(v_ordered_1826_) == 0)
{
lean_object* v_size_1837_; 
v_size_1837_ = lean_ctor_get(v_ordered_1826_, 0);
lean_inc(v_size_1837_);
v___y_1833_ = v_size_1837_;
goto v___jp_1832_;
}
else
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_unsigned_to_nat(0u);
v___y_1833_ = v___x_1838_;
goto v___jp_1832_;
}
v___jp_1820_:
{
lean_object* v_result_1823_; lean_object* v___x_1824_; lean_object* v_a_1825_; 
v_result_1823_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_1824_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_orBounds_spec__0(v_snd_1822_, v_bs_1819_, v_as_1818_, v_result_1823_, v_ordered_1821_);
lean_dec_ref(v_as_1818_);
lean_dec_ref(v_bs_1819_);
v_a_1825_ = lean_ctor_get(v___x_1824_, 0);
lean_inc(v_a_1825_);
lean_dec_ref(v___x_1824_);
return v_a_1825_;
}
v___jp_1827_:
{
uint8_t v___x_1830_; 
v___x_1830_ = lean_nat_dec_le(v___y_1828_, v___y_1829_);
lean_dec(v___y_1829_);
lean_dec(v___y_1828_);
if (v___x_1830_ == 0)
{
lean_object* v_ordered_1831_; 
v_ordered_1831_ = lean_ctor_get(v_bs_1819_, 0);
lean_inc_ref(v_as_1818_);
lean_inc(v_ordered_1831_);
v_ordered_1821_ = v_ordered_1831_;
v_snd_1822_ = v_as_1818_;
goto v___jp_1820_;
}
else
{
lean_inc_ref(v_bs_1819_);
lean_inc(v_ordered_1826_);
v_ordered_1821_ = v_ordered_1826_;
v_snd_1822_ = v_bs_1819_;
goto v___jp_1820_;
}
}
v___jp_1832_:
{
lean_object* v_ordered_1834_; 
v_ordered_1834_ = lean_ctor_get(v_bs_1819_, 0);
if (lean_obj_tag(v_ordered_1834_) == 0)
{
lean_object* v_size_1835_; 
v_size_1835_ = lean_ctor_get(v_ordered_1834_, 0);
lean_inc(v_size_1835_);
v___y_1828_ = v___y_1833_;
v___y_1829_ = v_size_1835_;
goto v___jp_1827_;
}
else
{
lean_object* v___x_1836_; 
v___x_1836_ = lean_unsigned_to_nat(0u);
v___y_1828_ = v___y_1833_;
v___y_1829_ = v___x_1836_;
goto v___jp_1827_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(lean_object* v_a_1839_, lean_object* v_x_1840_){
_start:
{
if (lean_obj_tag(v_x_1840_) == 0)
{
lean_object* v___x_1841_; 
v___x_1841_ = lean_box(0);
return v___x_1841_;
}
else
{
lean_object* v_key_1842_; lean_object* v_value_1843_; lean_object* v_tail_1844_; size_t v___x_1845_; size_t v___x_1846_; uint8_t v___x_1847_; 
v_key_1842_ = lean_ctor_get(v_x_1840_, 0);
v_value_1843_ = lean_ctor_get(v_x_1840_, 1);
v_tail_1844_ = lean_ctor_get(v_x_1840_, 2);
v___x_1845_ = lean_ptr_addr(v_key_1842_);
v___x_1846_ = lean_ptr_addr(v_a_1839_);
v___x_1847_ = lean_usize_dec_eq(v___x_1845_, v___x_1846_);
if (v___x_1847_ == 0)
{
v_x_1840_ = v_tail_1844_;
goto _start;
}
else
{
lean_object* v___x_1849_; 
lean_inc(v_value_1843_);
v___x_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1849_, 0, v_value_1843_);
return v___x_1849_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg___boxed(lean_object* v_a_1850_, lean_object* v_x_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__0___redArg(v_a_1850_, v_x_1851_);
lean_dec(v_x_1851_);
lean_dec_ref(v_a_1850_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(lean_object* v_x_1853_, lean_object* v_x_1854_){
_start:
{
if (lean_obj_tag(v_x_1854_) == 0)
{
return v_x_1853_;
}
else
{
lean_object* v_key_1855_; lean_object* v_value_1856_; lean_object* v_tail_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1883_; 
v_key_1855_ = lean_ctor_get(v_x_1854_, 0);
v_value_1856_ = lean_ctor_get(v_x_1854_, 1);
v_tail_1857_ = lean_ctor_get(v_x_1854_, 2);
v_isSharedCheck_1883_ = !lean_is_exclusive(v_x_1854_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1859_ = v_x_1854_;
v_isShared_1860_ = v_isSharedCheck_1883_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_tail_1857_);
lean_inc(v_value_1856_);
lean_inc(v_key_1855_);
lean_dec(v_x_1854_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1883_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v___x_1861_; size_t v___x_1862_; size_t v___x_1863_; size_t v___x_1864_; uint64_t v___x_1865_; uint64_t v___x_1866_; uint64_t v___x_1867_; uint64_t v_fold_1868_; uint64_t v___x_1869_; uint64_t v___x_1870_; uint64_t v___x_1871_; size_t v___x_1872_; size_t v___x_1873_; size_t v___x_1874_; size_t v___x_1875_; size_t v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1879_; 
v___x_1861_ = lean_array_get_size(v_x_1853_);
v___x_1862_ = lean_ptr_addr(v_key_1855_);
v___x_1863_ = ((size_t)3ULL);
v___x_1864_ = lean_usize_shift_right(v___x_1862_, v___x_1863_);
v___x_1865_ = lean_usize_to_uint64(v___x_1864_);
v___x_1866_ = 32ULL;
v___x_1867_ = lean_uint64_shift_right(v___x_1865_, v___x_1866_);
v_fold_1868_ = lean_uint64_xor(v___x_1865_, v___x_1867_);
v___x_1869_ = 16ULL;
v___x_1870_ = lean_uint64_shift_right(v_fold_1868_, v___x_1869_);
v___x_1871_ = lean_uint64_xor(v_fold_1868_, v___x_1870_);
v___x_1872_ = lean_uint64_to_usize(v___x_1871_);
v___x_1873_ = lean_usize_of_nat(v___x_1861_);
v___x_1874_ = ((size_t)1ULL);
v___x_1875_ = lean_usize_sub(v___x_1873_, v___x_1874_);
v___x_1876_ = lean_usize_land(v___x_1872_, v___x_1875_);
v___x_1877_ = lean_array_uget_borrowed(v_x_1853_, v___x_1876_);
lean_inc(v___x_1877_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 2, v___x_1877_);
v___x_1879_ = v___x_1859_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_key_1855_);
lean_ctor_set(v_reuseFailAlloc_1882_, 1, v_value_1856_);
lean_ctor_set(v_reuseFailAlloc_1882_, 2, v___x_1877_);
v___x_1879_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
lean_object* v___x_1880_; 
v___x_1880_ = lean_array_uset(v_x_1853_, v___x_1876_, v___x_1879_);
v_x_1853_ = v___x_1880_;
v_x_1854_ = v_tail_1857_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1___redArg(lean_object* v_i_1884_, lean_object* v_source_1885_, lean_object* v_target_1886_){
_start:
{
lean_object* v___x_1887_; uint8_t v___x_1888_; 
v___x_1887_ = lean_array_get_size(v_source_1885_);
v___x_1888_ = lean_nat_dec_lt(v_i_1884_, v___x_1887_);
if (v___x_1888_ == 0)
{
lean_dec_ref(v_source_1885_);
lean_dec(v_i_1884_);
return v_target_1886_;
}
else
{
lean_object* v_es_1889_; lean_object* v___x_1890_; lean_object* v_source_1891_; lean_object* v_target_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
v_es_1889_ = lean_array_fget(v_source_1885_, v_i_1884_);
v___x_1890_ = lean_box(0);
v_source_1891_ = lean_array_fset(v_source_1885_, v_i_1884_, v___x_1890_);
v_target_1892_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar_spec__1_spec__1_spec__2___redArg(v_target_1886_, v_es_1889_);
v___x_1893_ = lean_unsigned_to_nat(1u);
v___x_1894_ = lean_nat_add(v_i_1884_, v___x_1893_);
lean_dec(v_i_1884_);
v_i_1884_ = v___x_1894_;
v_source_1885_ = v_source_1891_;
v_target_1886_ = v_target_1892_;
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
if (lean_obj_tag(v___x_1914_) == 0)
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
if (lean_obj_tag(v___x_1954_) == 0)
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
else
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
if (lean_obj_tag(v_x_2048_) == 0)
{
return v_x_2047_;
}
else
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
lean_object* v_es_2080_; lean_object* v___x_2081_; lean_object* v_source_2082_; lean_object* v_target_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v_es_2080_ = lean_array_fget(v_source_2076_, v_i_2075_);
v___x_2081_ = lean_box(0);
v_source_2082_ = lean_array_fset(v_source_2076_, v_i_2075_, v___x_2081_);
v_target_2083_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_target_2077_, v_es_2080_);
v___x_2084_ = lean_unsigned_to_nat(1u);
v___x_2085_ = lean_nat_add(v_i_2075_, v___x_2084_);
lean_dec(v_i_2075_);
v_i_2075_ = v___x_2085_;
v_source_2076_ = v_source_2082_;
v_target_2077_ = v_target_2083_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(lean_object* v_data_2087_){
_start:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v_nbuckets_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; 
v___x_2088_ = lean_array_get_size(v_data_2087_);
v___x_2089_ = lean_unsigned_to_nat(2u);
v_nbuckets_2090_ = lean_nat_mul(v___x_2088_, v___x_2089_);
v___x_2091_ = lean_unsigned_to_nat(0u);
v___x_2092_ = lean_box(0);
v___x_2093_ = lean_mk_array(v_nbuckets_2090_, v___x_2092_);
v___x_2094_ = lean_array_propagate_mark(v_data_2087_, v___x_2093_);
v___x_2095_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v___x_2091_, v_data_2087_, v___x_2094_);
return v___x_2095_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(lean_object* v_a_2096_, lean_object* v_x_2097_){
_start:
{
if (lean_obj_tag(v_x_2097_) == 0)
{
lean_object* v___x_2098_; 
v___x_2098_ = lean_box(0);
return v___x_2098_;
}
else
{
lean_object* v_key_2099_; lean_object* v_value_2100_; lean_object* v_tail_2101_; uint8_t v___x_2102_; 
v_key_2099_ = lean_ctor_get(v_x_2097_, 0);
v_value_2100_ = lean_ctor_get(v_x_2097_, 1);
v_tail_2101_ = lean_ctor_get(v_x_2097_, 2);
v___x_2102_ = l_Int_Internal_Linear_instBEqPoly_beq(v_key_2099_, v_a_2096_);
if (v___x_2102_ == 0)
{
v_x_2097_ = v_tail_2101_;
goto _start;
}
else
{
lean_object* v___x_2104_; 
lean_inc(v_value_2100_);
v___x_2104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2104_, 0, v_value_2100_);
return v___x_2104_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg___boxed(lean_object* v_a_2105_, lean_object* v_x_2106_){
_start:
{
lean_object* v_res_2107_; 
v_res_2107_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2105_, v_x_2106_);
lean_dec(v_x_2106_);
lean_dec_ref(v_a_2105_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(lean_object* v_lin_2108_, lean_object* v_a_2109_){
_start:
{
lean_object* v___x_2111_; lean_object* v_vars_2112_; lean_object* v_directions_2113_; lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2166_; 
v___x_2111_ = lean_st_ref_take(v_a_2109_);
v_vars_2112_ = lean_ctor_get(v___x_2111_, 0);
v_directions_2113_ = lean_ctor_get(v___x_2111_, 1);
v_isSharedCheck_2166_ = !lean_is_exclusive(v___x_2111_);
if (v_isSharedCheck_2166_ == 0)
{
v___x_2115_ = v___x_2111_;
v_isShared_2116_ = v_isSharedCheck_2166_;
goto v_resetjp_2114_;
}
else
{
lean_inc(v_directions_2113_);
lean_inc(v_vars_2112_);
lean_dec(v___x_2111_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2166_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v_size_2125_; lean_object* v_buckets_2126_; lean_object* v___x_2127_; uint64_t v___x_2128_; uint64_t v___x_2129_; uint64_t v___x_2130_; uint64_t v_fold_2131_; uint64_t v___x_2132_; uint64_t v___x_2133_; uint64_t v___x_2134_; size_t v___x_2135_; size_t v___x_2136_; size_t v___x_2137_; size_t v___x_2138_; size_t v___x_2139_; lean_object* v_bkt_2140_; lean_object* v___x_2141_; 
v_size_2125_ = lean_ctor_get(v_directions_2113_, 0);
v_buckets_2126_ = lean_ctor_get(v_directions_2113_, 1);
v___x_2127_ = lean_array_get_size(v_buckets_2126_);
v___x_2128_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_lin_2108_);
v___x_2129_ = 32ULL;
v___x_2130_ = lean_uint64_shift_right(v___x_2128_, v___x_2129_);
v_fold_2131_ = lean_uint64_xor(v___x_2128_, v___x_2130_);
v___x_2132_ = 16ULL;
v___x_2133_ = lean_uint64_shift_right(v_fold_2131_, v___x_2132_);
v___x_2134_ = lean_uint64_xor(v_fold_2131_, v___x_2133_);
v___x_2135_ = lean_uint64_to_usize(v___x_2134_);
v___x_2136_ = lean_usize_of_nat(v___x_2127_);
v___x_2137_ = ((size_t)1ULL);
v___x_2138_ = lean_usize_sub(v___x_2136_, v___x_2137_);
v___x_2139_ = lean_usize_land(v___x_2135_, v___x_2138_);
v_bkt_2140_ = lean_array_uget_borrowed(v_buckets_2126_, v___x_2139_);
v___x_2141_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_lin_2108_, v_bkt_2140_);
if (lean_obj_tag(v___x_2141_) == 0)
{
lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2162_; 
lean_inc_ref(v_buckets_2126_);
lean_inc(v_size_2125_);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_directions_2113_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; 
v_unused_2163_ = lean_ctor_get(v_directions_2113_, 1);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_directions_2113_, 0);
lean_dec(v_unused_2164_);
v___x_2143_ = v_directions_2113_;
v_isShared_2144_ = v_isSharedCheck_2162_;
goto v_resetjp_2142_;
}
else
{
lean_dec(v_directions_2113_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2162_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2145_; lean_object* v_size_x27_2146_; lean_object* v___x_2147_; lean_object* v_buckets_x27_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; 
v___x_2145_ = lean_unsigned_to_nat(1u);
v_size_x27_2146_ = lean_nat_add(v_size_2125_, v___x_2145_);
lean_inc(v_bkt_2140_);
lean_inc(v_size_2125_);
v___x_2147_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2147_, 0, v_lin_2108_);
lean_ctor_set(v___x_2147_, 1, v_size_2125_);
lean_ctor_set(v___x_2147_, 2, v_bkt_2140_);
v_buckets_x27_2148_ = lean_array_uset(v_buckets_2126_, v___x_2139_, v___x_2147_);
v___x_2149_ = lean_unsigned_to_nat(4u);
v___x_2150_ = lean_nat_mul(v_size_x27_2146_, v___x_2149_);
v___x_2151_ = lean_unsigned_to_nat(3u);
v___x_2152_ = lean_nat_div(v___x_2150_, v___x_2151_);
lean_dec(v___x_2150_);
v___x_2153_ = lean_array_get_size(v_buckets_x27_2148_);
v___x_2154_ = lean_nat_dec_le(v___x_2152_, v___x_2153_);
lean_dec(v___x_2152_);
if (v___x_2154_ == 0)
{
lean_object* v_val_2155_; lean_object* v___x_2157_; 
v_val_2155_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_buckets_x27_2148_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 1, v_val_2155_);
lean_ctor_set(v___x_2143_, 0, v_size_x27_2146_);
v___x_2157_ = v___x_2143_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_size_x27_2146_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_val_2155_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
v___y_2118_ = v___x_2157_;
v___y_2119_ = v_size_2125_;
goto v___jp_2117_;
}
}
else
{
lean_object* v___x_2160_; 
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 1, v_buckets_x27_2148_);
lean_ctor_set(v___x_2143_, 0, v_size_x27_2146_);
v___x_2160_ = v___x_2143_;
goto v_reusejp_2159_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v_size_x27_2146_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_buckets_x27_2148_);
v___x_2160_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2159_;
}
v_reusejp_2159_:
{
v___y_2118_ = v___x_2160_;
v___y_2119_ = v_size_2125_;
goto v___jp_2117_;
}
}
}
}
else
{
lean_object* v_val_2165_; 
lean_dec_ref(v_lin_2108_);
v_val_2165_ = lean_ctor_get(v___x_2141_, 0);
lean_inc(v_val_2165_);
lean_dec_ref_known(v___x_2141_, 1);
v___y_2118_ = v_directions_2113_;
v___y_2119_ = v_val_2165_;
goto v___jp_2117_;
}
v___jp_2117_:
{
lean_object* v___x_2121_; 
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 1, v___y_2118_);
v___x_2121_ = v___x_2115_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v_vars_2112_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v___y_2118_);
v___x_2121_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2122_ = lean_st_ref_put(v_a_2109_, v___x_2121_);
v___x_2123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2123_, 0, v___y_2119_);
return v___x_2123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg___boxed(lean_object* v_lin_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_){
_start:
{
lean_object* v_res_2170_; 
v_res_2170_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2167_, v_a_2168_);
lean_dec(v_a_2168_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(lean_object* v_lin_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v_lin_2171_, v_a_2172_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___boxed(lean_object* v_lin_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection(v_lin_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_, v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_);
lean_dec(v_a_2196_);
lean_dec_ref(v_a_2195_);
lean_dec(v_a_2194_);
lean_dec_ref(v_a_2193_);
lean_dec(v_a_2192_);
lean_dec_ref(v_a_2191_);
lean_dec(v_a_2190_);
lean_dec_ref(v_a_2189_);
lean_dec(v_a_2188_);
lean_dec(v_a_2187_);
lean_dec(v_a_2186_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(lean_object* v_00_u03b2_2199_, lean_object* v_a_2200_, lean_object* v_x_2201_){
_start:
{
lean_object* v___x_2202_; 
v___x_2202_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___redArg(v_a_2200_, v_x_2201_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0___boxed(lean_object* v_00_u03b2_2203_, lean_object* v_a_2204_, lean_object* v_x_2205_){
_start:
{
lean_object* v_res_2206_; 
v_res_2206_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__0(v_00_u03b2_2203_, v_a_2204_, v_x_2205_);
lean_dec(v_x_2205_);
lean_dec_ref(v_a_2204_);
return v_res_2206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1(lean_object* v_00_u03b2_2207_, lean_object* v_data_2208_){
_start:
{
lean_object* v___x_2209_; 
v___x_2209_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1___redArg(v_data_2208_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1(lean_object* v_00_u03b2_2210_, lean_object* v_i_2211_, lean_object* v_source_2212_, lean_object* v_target_2213_){
_start:
{
lean_object* v___x_2214_; 
v___x_2214_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1___redArg(v_i_2211_, v_source_2212_, v_target_2213_);
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2215_, lean_object* v_x_2216_, lean_object* v_x_2217_){
_start:
{
lean_object* v___x_2218_; 
v___x_2218_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection_spec__1_spec__1_spec__2___redArg(v_x_2216_, v_x_2217_);
return v___x_2218_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(lean_object* v_k_2219_, lean_object* v_t_2220_){
_start:
{
if (lean_obj_tag(v_t_2220_) == 0)
{
lean_object* v_k_2221_; lean_object* v_l_2222_; lean_object* v_r_2223_; uint8_t v___x_2224_; 
v_k_2221_ = lean_ctor_get(v_t_2220_, 1);
v_l_2222_ = lean_ctor_get(v_t_2220_, 3);
v_r_2223_ = lean_ctor_get(v_t_2220_, 4);
v___x_2224_ = lean_nat_dec_lt(v_k_2219_, v_k_2221_);
if (v___x_2224_ == 0)
{
uint8_t v___x_2225_; 
v___x_2225_ = lean_nat_dec_eq(v_k_2219_, v_k_2221_);
if (v___x_2225_ == 0)
{
v_t_2220_ = v_r_2223_;
goto _start;
}
else
{
return v___x_2225_;
}
}
else
{
v_t_2220_ = v_l_2222_;
goto _start;
}
}
else
{
uint8_t v___x_2228_; 
v___x_2228_ = 0;
return v___x_2228_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg___boxed(lean_object* v_k_2229_, lean_object* v_t_2230_){
_start:
{
uint8_t v_res_2231_; lean_object* v_r_2232_; 
v_res_2231_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2229_, v_t_2230_);
lean_dec(v_t_2230_);
lean_dec(v_k_2229_);
v_r_2232_ = lean_box(v_res_2231_);
return v_r_2232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(lean_object* v_e_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
lean_object* v_e_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v_t_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; uint8_t v___x_2482_; 
v___x_2482_ = l_Lean_Expr_hasExprMVar(v_e_2258_);
if (v___x_2482_ == 0)
{
lean_inc_ref(v_e_2258_);
v_t_2299_ = v_e_2258_;
v___y_2300_ = v___y_2259_;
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
goto v___jp_2298_;
}
else
{
lean_object* v___x_2483_; 
lean_inc_ref(v_e_2258_);
v___x_2483_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2258_, v___y_2267_);
if (lean_obj_tag(v___x_2483_) == 0)
{
lean_object* v_a_2484_; 
v_a_2484_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_a_2484_);
lean_dec_ref_known(v___x_2483_, 1);
v_t_2299_ = v_a_2484_;
v___y_2300_ = v___y_2259_;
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
goto v___jp_2298_;
}
else
{
lean_object* v_a_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2492_; 
lean_dec_ref(v_e_2258_);
v_a_2485_ = lean_ctor_get(v___x_2483_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2483_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2487_ = v___x_2483_;
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_a_2485_);
lean_dec(v___x_2483_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2490_; 
if (v_isShared_2488_ == 0)
{
v___x_2490_ = v___x_2487_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v_a_2485_);
v___x_2490_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
return v___x_2490_;
}
}
}
}
v___jp_2271_:
{
lean_object* v___x_2280_; 
v___x_2280_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewVar___redArg(v_e_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_);
if (lean_obj_tag(v___x_2280_) == 0)
{
lean_object* v_a_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2289_; 
v_a_2281_ = lean_ctor_get(v___x_2280_, 0);
v_isSharedCheck_2289_ = !lean_is_exclusive(v___x_2280_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2283_ = v___x_2280_;
v_isShared_2284_ = v_isSharedCheck_2289_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_a_2281_);
lean_dec(v___x_2280_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2289_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v___x_2285_; lean_object* v___x_2287_; 
v___x_2285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2285_, 0, v_a_2281_);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 0, v___x_2285_);
v___x_2287_ = v___x_2283_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
else
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2297_; 
v_a_2290_ = lean_ctor_get(v___x_2280_, 0);
v_isSharedCheck_2297_ = !lean_is_exclusive(v___x_2280_);
if (v_isSharedCheck_2297_ == 0)
{
v___x_2292_ = v___x_2280_;
v_isShared_2293_ = v_isSharedCheck_2297_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2280_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2297_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2295_; 
if (v_isShared_2293_ == 0)
{
v___x_2295_ = v___x_2292_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_a_2290_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
}
}
v___jp_2298_:
{
lean_object* v___x_2311_; uint8_t v___x_2312_; 
v___x_2311_ = l_Lean_Expr_cleanupAnnotations(v_t_2299_);
lean_dec_ref(v_t_2299_);
v___x_2312_ = l_Lean_Expr_isApp(v___x_2311_);
if (v___x_2312_ == 0)
{
lean_dec_ref(v___x_2311_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2313_; uint8_t v___x_2314_; 
v___x_2313_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2311_);
v___x_2314_ = l_Lean_Expr_isApp(v___x_2313_);
if (v___x_2314_ == 0)
{
lean_dec_ref(v___x_2313_);
lean_dec_ref(v___x_2311_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2315_; uint8_t v___x_2316_; 
v___x_2315_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2313_);
v___x_2316_ = l_Lean_Expr_isApp(v___x_2315_);
if (v___x_2316_ == 0)
{
lean_dec_ref(v___x_2315_);
lean_dec_ref(v___x_2313_);
lean_dec_ref(v___x_2311_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v_arg_2317_; lean_object* v_arg_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v_arg_2317_ = lean_ctor_get(v___x_2311_, 1);
lean_inc_ref(v_arg_2317_);
lean_dec_ref(v___x_2311_);
v_arg_2318_ = lean_ctor_get(v___x_2313_, 1);
lean_inc_ref(v_arg_2318_);
lean_dec_ref(v___x_2313_);
v___x_2319_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2315_);
v___x_2320_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__2));
v___x_2321_ = l_Lean_Expr_isConstOf(v___x_2319_, v___x_2320_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2322_; uint8_t v___x_2323_; 
v___x_2322_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__5));
v___x_2323_ = l_Lean_Expr_isConstOf(v___x_2319_, v___x_2322_);
if (v___x_2323_ == 0)
{
uint8_t v___x_2324_; 
v___x_2324_ = l_Lean_Expr_isApp(v___x_2319_);
if (v___x_2324_ == 0)
{
lean_dec_ref(v___x_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v___x_2315_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2325_; uint8_t v___x_2326_; 
v___x_2325_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2319_);
lean_dec_ref(v___x_2319_);
v___x_2326_ = l_Lean_Expr_isApp(v___x_2325_);
if (v___x_2326_ == 0)
{
lean_dec_ref(v___x_2325_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v___x_2315_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2327_; uint8_t v___x_2328_; 
v___x_2327_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2325_);
lean_dec_ref(v___x_2325_);
v___x_2328_ = l_Lean_Expr_isApp(v___x_2327_);
if (v___x_2328_ == 0)
{
lean_dec_ref(v___x_2327_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v___x_2315_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v_arg_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v___x_2332_; 
v_arg_2329_ = lean_ctor_get(v___x_2315_, 1);
lean_inc_ref(v_arg_2329_);
lean_dec_ref(v___x_2315_);
v___x_2330_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2327_);
lean_dec_ref(v___x_2327_);
v___x_2331_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__8));
v___x_2332_ = l_Lean_Expr_isConstOf(v___x_2330_, v___x_2331_);
if (v___x_2332_ == 0)
{
lean_object* v___x_2333_; uint8_t v___x_2334_; 
v___x_2333_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__11));
v___x_2334_ = l_Lean_Expr_isConstOf(v___x_2330_, v___x_2333_);
if (v___x_2334_ == 0)
{
lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2335_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___closed__14));
v___x_2336_ = l_Lean_Expr_isConstOf(v___x_2330_, v___x_2335_);
lean_dec_ref(v___x_2330_);
if (v___x_2336_ == 0)
{
lean_dec_ref(v_arg_2329_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2337_; 
v___x_2337_ = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_2329_, v___y_2308_);
if (lean_obj_tag(v___x_2337_) == 0)
{
lean_object* v_a_2338_; uint8_t v___x_2339_; 
v_a_2338_ = lean_ctor_get(v___x_2337_, 0);
lean_inc(v_a_2338_);
lean_dec_ref_known(v___x_2337_, 1);
v___x_2339_ = lean_unbox(v_a_2338_);
lean_dec(v_a_2338_);
if (v___x_2339_ == 0)
{
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2340_; 
lean_dec_ref(v_e_2258_);
v___x_2340_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2340_) == 0)
{
lean_object* v_a_2341_; lean_object* v___x_2342_; 
v_a_2341_ = lean_ctor_get(v___x_2340_, 0);
lean_inc(v_a_2341_);
lean_dec_ref_known(v___x_2340_, 1);
v___x_2342_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2317_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2342_) == 0)
{
lean_object* v_a_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2351_; 
v_a_2343_ = lean_ctor_get(v___x_2342_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2345_ = v___x_2342_;
v_isShared_2346_ = v_isSharedCheck_2351_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_a_2343_);
lean_dec(v___x_2342_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2351_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2347_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2347_, 0, v_a_2341_);
lean_ctor_set(v___x_2347_, 1, v_a_2343_);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 0, v___x_2347_);
v___x_2349_ = v___x_2345_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
}
else
{
lean_dec(v_a_2341_);
return v___x_2342_;
}
}
else
{
lean_dec_ref(v_arg_2317_);
return v___x_2340_;
}
}
}
else
{
lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2359_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v_e_2258_);
v_a_2352_ = lean_ctor_get(v___x_2337_, 0);
v_isSharedCheck_2359_ = !lean_is_exclusive(v___x_2337_);
if (v_isSharedCheck_2359_ == 0)
{
v___x_2354_ = v___x_2337_;
v_isShared_2355_ = v_isSharedCheck_2359_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_dec(v___x_2337_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2359_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v___x_2357_; 
if (v_isShared_2355_ == 0)
{
v___x_2357_ = v___x_2354_;
goto v_reusejp_2356_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v_a_2352_);
v___x_2357_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2356_;
}
v_reusejp_2356_:
{
return v___x_2357_;
}
}
}
}
}
else
{
lean_object* v___x_2360_; 
lean_dec_ref(v___x_2330_);
v___x_2360_ = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_arg_2329_, v___y_2308_);
if (lean_obj_tag(v___x_2360_) == 0)
{
lean_object* v_a_2361_; uint8_t v___x_2362_; 
v_a_2361_ = lean_ctor_get(v___x_2360_, 0);
lean_inc(v_a_2361_);
lean_dec_ref_known(v___x_2360_, 1);
v___x_2362_ = lean_unbox(v_a_2361_);
lean_dec(v_a_2361_);
if (v___x_2362_ == 0)
{
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2363_; 
lean_dec_ref(v_e_2258_);
v___x_2363_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; lean_object* v___x_2365_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_a_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v___x_2365_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2317_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2365_) == 0)
{
lean_object* v_a_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2374_; 
v_a_2366_ = lean_ctor_get(v___x_2365_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v___x_2365_);
if (v_isSharedCheck_2374_ == 0)
{
v___x_2368_ = v___x_2365_;
v_isShared_2369_ = v_isSharedCheck_2374_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_a_2366_);
lean_dec(v___x_2365_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2374_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___x_2370_; lean_object* v___x_2372_; 
v___x_2370_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2370_, 0, v_a_2364_);
lean_ctor_set(v___x_2370_, 1, v_a_2366_);
if (v_isShared_2369_ == 0)
{
lean_ctor_set(v___x_2368_, 0, v___x_2370_);
v___x_2372_ = v___x_2368_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2370_);
v___x_2372_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
return v___x_2372_;
}
}
}
else
{
lean_dec(v_a_2364_);
return v___x_2365_;
}
}
else
{
lean_dec_ref(v_arg_2317_);
return v___x_2363_;
}
}
}
else
{
lean_object* v_a_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2382_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v_e_2258_);
v_a_2375_ = lean_ctor_get(v___x_2360_, 0);
v_isSharedCheck_2382_ = !lean_is_exclusive(v___x_2360_);
if (v_isSharedCheck_2382_ == 0)
{
v___x_2377_ = v___x_2360_;
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_a_2375_);
lean_dec(v___x_2360_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2380_; 
if (v_isShared_2378_ == 0)
{
v___x_2380_ = v___x_2377_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v_a_2375_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
return v___x_2380_;
}
}
}
}
}
else
{
lean_object* v___x_2383_; 
lean_dec_ref(v___x_2330_);
v___x_2383_ = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_2329_, v___y_2308_);
if (lean_obj_tag(v___x_2383_) == 0)
{
lean_object* v_a_2384_; uint8_t v___x_2385_; 
v_a_2384_ = lean_ctor_get(v___x_2383_, 0);
lean_inc(v_a_2384_);
lean_dec_ref_known(v___x_2383_, 1);
v___x_2385_ = lean_unbox(v_a_2384_);
lean_dec(v_a_2384_);
if (v___x_2385_ == 0)
{
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2386_; 
lean_inc_ref(v_arg_2318_);
v___x_2386_ = l_Lean_Meta_getIntValue_x3f(v_arg_2318_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2386_) == 0)
{
lean_object* v_a_2387_; 
v_a_2387_ = lean_ctor_get(v___x_2386_, 0);
lean_inc(v_a_2387_);
lean_dec_ref_known(v___x_2386_, 1);
if (lean_obj_tag(v_a_2387_) == 0)
{
lean_object* v___x_2388_; 
v___x_2388_ = l_Lean_Meta_getIntValue_x3f(v_arg_2317_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2388_) == 0)
{
lean_object* v_a_2389_; 
v_a_2389_ = lean_ctor_get(v___x_2388_, 0);
lean_inc(v_a_2389_);
lean_dec_ref_known(v___x_2388_, 1);
if (lean_obj_tag(v_a_2389_) == 0)
{
lean_dec_ref(v_arg_2318_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v_val_2390_; lean_object* v___x_2391_; 
lean_dec_ref(v_e_2258_);
v_val_2390_ = lean_ctor_get(v_a_2389_, 0);
lean_inc(v_val_2390_);
lean_dec_ref_known(v_a_2389_, 1);
v___x_2391_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2318_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2391_) == 0)
{
lean_object* v_a_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2400_; 
v_a_2392_ = lean_ctor_get(v___x_2391_, 0);
v_isSharedCheck_2400_ = !lean_is_exclusive(v___x_2391_);
if (v_isSharedCheck_2400_ == 0)
{
v___x_2394_ = v___x_2391_;
v_isShared_2395_ = v_isSharedCheck_2400_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_a_2392_);
lean_dec(v___x_2391_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2400_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v___x_2396_; lean_object* v___x_2398_; 
v___x_2396_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2396_, 0, v_a_2392_);
lean_ctor_set(v___x_2396_, 1, v_val_2390_);
if (v_isShared_2395_ == 0)
{
lean_ctor_set(v___x_2394_, 0, v___x_2396_);
v___x_2398_ = v___x_2394_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2399_; 
v_reuseFailAlloc_2399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2399_, 0, v___x_2396_);
v___x_2398_ = v_reuseFailAlloc_2399_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
return v___x_2398_;
}
}
}
else
{
lean_dec(v_val_2390_);
return v___x_2391_;
}
}
}
else
{
lean_object* v_a_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2408_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2258_);
v_a_2401_ = lean_ctor_get(v___x_2388_, 0);
v_isSharedCheck_2408_ = !lean_is_exclusive(v___x_2388_);
if (v_isSharedCheck_2408_ == 0)
{
v___x_2403_ = v___x_2388_;
v_isShared_2404_ = v_isSharedCheck_2408_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_a_2401_);
lean_dec(v___x_2388_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2408_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v___x_2406_; 
if (v_isShared_2404_ == 0)
{
v___x_2406_ = v___x_2403_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v_a_2401_);
v___x_2406_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
return v___x_2406_;
}
}
}
}
else
{
lean_object* v_val_2409_; lean_object* v___x_2410_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_e_2258_);
v_val_2409_ = lean_ctor_get(v_a_2387_, 0);
lean_inc(v_val_2409_);
lean_dec_ref_known(v_a_2387_, 1);
v___x_2410_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2317_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2410_) == 0)
{
lean_object* v_a_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2419_; 
v_a_2411_ = lean_ctor_get(v___x_2410_, 0);
v_isSharedCheck_2419_ = !lean_is_exclusive(v___x_2410_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2413_ = v___x_2410_;
v_isShared_2414_ = v_isSharedCheck_2419_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_a_2411_);
lean_dec(v___x_2410_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2419_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2415_; lean_object* v___x_2417_; 
v___x_2415_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2415_, 0, v_val_2409_);
lean_ctor_set(v___x_2415_, 1, v_a_2411_);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 0, v___x_2415_);
v___x_2417_ = v___x_2413_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v___x_2415_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
else
{
lean_dec(v_val_2409_);
return v___x_2410_;
}
}
}
else
{
lean_object* v_a_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2427_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v_e_2258_);
v_a_2420_ = lean_ctor_get(v___x_2386_, 0);
v_isSharedCheck_2427_ = !lean_is_exclusive(v___x_2386_);
if (v_isSharedCheck_2427_ == 0)
{
v___x_2422_ = v___x_2386_;
v_isShared_2423_ = v_isSharedCheck_2427_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_a_2420_);
lean_dec(v___x_2386_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2427_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v___x_2425_; 
if (v_isShared_2423_ == 0)
{
v___x_2425_ = v___x_2422_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2426_, 0, v_a_2420_);
v___x_2425_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
return v___x_2425_;
}
}
}
}
}
else
{
lean_object* v_a_2428_; lean_object* v___x_2430_; uint8_t v_isShared_2431_; uint8_t v_isSharedCheck_2435_; 
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v_e_2258_);
v_a_2428_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2430_ = v___x_2383_;
v_isShared_2431_ = v_isSharedCheck_2435_;
goto v_resetjp_2429_;
}
else
{
lean_inc(v_a_2428_);
lean_dec(v___x_2383_);
v___x_2430_ = lean_box(0);
v_isShared_2431_ = v_isSharedCheck_2435_;
goto v_resetjp_2429_;
}
v_resetjp_2429_:
{
lean_object* v___x_2433_; 
if (v_isShared_2431_ == 0)
{
v___x_2433_ = v___x_2430_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v_a_2428_);
v___x_2433_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
return v___x_2433_;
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
lean_object* v___x_2436_; 
lean_dec_ref(v___x_2319_);
lean_dec_ref(v_arg_2318_);
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v___x_2315_);
lean_inc_ref(v_e_2258_);
v___x_2436_ = l_Lean_Meta_getIntValue_x3f(v_e_2258_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2436_) == 0)
{
lean_object* v_a_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2452_; 
v_a_2437_ = lean_ctor_get(v___x_2436_, 0);
v_isSharedCheck_2452_ = !lean_is_exclusive(v___x_2436_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2439_ = v___x_2436_;
v_isShared_2440_ = v_isSharedCheck_2452_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_a_2437_);
lean_dec(v___x_2436_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2452_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
if (lean_obj_tag(v_a_2437_) == 1)
{
lean_object* v_val_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2451_; 
lean_dec_ref(v_e_2258_);
v_val_2441_ = lean_ctor_get(v_a_2437_, 0);
v_isSharedCheck_2451_ = !lean_is_exclusive(v_a_2437_);
if (v_isSharedCheck_2451_ == 0)
{
v___x_2443_ = v_a_2437_;
v_isShared_2444_ = v_isSharedCheck_2451_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_val_2441_);
lean_dec(v_a_2437_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2451_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v___x_2446_; 
if (v_isShared_2444_ == 0)
{
lean_ctor_set_tag(v___x_2443_, 0);
v___x_2446_ = v___x_2443_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v_val_2441_);
v___x_2446_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2448_; 
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 0, v___x_2446_);
v___x_2448_ = v___x_2439_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v___x_2446_);
v___x_2448_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
return v___x_2448_;
}
}
}
}
else
{
lean_del_object(v___x_2439_);
lean_dec(v_a_2437_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
}
}
else
{
lean_object* v_a_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2460_; 
lean_dec_ref(v_e_2258_);
v_a_2453_ = lean_ctor_get(v___x_2436_, 0);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2436_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2455_ = v___x_2436_;
v_isShared_2456_ = v_isSharedCheck_2460_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_a_2453_);
lean_dec(v___x_2436_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2460_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2458_; 
if (v_isShared_2456_ == 0)
{
v___x_2458_ = v___x_2455_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_a_2453_);
v___x_2458_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
return v___x_2458_;
}
}
}
}
}
else
{
lean_object* v___x_2461_; 
lean_dec_ref(v___x_2319_);
lean_dec_ref(v___x_2315_);
v___x_2461_ = l_Lean_Meta_Structural_isInstNegInt___redArg(v_arg_2318_, v___y_2308_);
if (lean_obj_tag(v___x_2461_) == 0)
{
lean_object* v_a_2462_; uint8_t v___x_2463_; 
v_a_2462_ = lean_ctor_get(v___x_2461_, 0);
lean_inc(v_a_2462_);
lean_dec_ref_known(v___x_2461_, 1);
v___x_2463_ = lean_unbox(v_a_2462_);
lean_dec(v_a_2462_);
if (v___x_2463_ == 0)
{
lean_dec_ref(v_arg_2317_);
v_e_2272_ = v_e_2258_;
v___y_2273_ = v___y_2300_;
v___y_2274_ = v___y_2305_;
v___y_2275_ = v___y_2306_;
v___y_2276_ = v___y_2307_;
v___y_2277_ = v___y_2308_;
v___y_2278_ = v___y_2309_;
v___y_2279_ = v___y_2310_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2464_; 
lean_dec_ref(v_e_2258_);
v___x_2464_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_arg_2317_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
if (lean_obj_tag(v___x_2464_) == 0)
{
lean_object* v_a_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2473_; 
v_a_2465_ = lean_ctor_get(v___x_2464_, 0);
v_isSharedCheck_2473_ = !lean_is_exclusive(v___x_2464_);
if (v_isSharedCheck_2473_ == 0)
{
v___x_2467_ = v___x_2464_;
v_isShared_2468_ = v_isSharedCheck_2473_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_a_2465_);
lean_dec(v___x_2464_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2473_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v___x_2469_; lean_object* v___x_2471_; 
v___x_2469_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2469_, 0, v_a_2465_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 0, v___x_2469_);
v___x_2471_ = v___x_2467_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v___x_2469_);
v___x_2471_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
return v___x_2471_;
}
}
}
else
{
return v___x_2464_;
}
}
}
else
{
lean_object* v_a_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2481_; 
lean_dec_ref(v_arg_2317_);
lean_dec_ref(v_e_2258_);
v_a_2474_ = lean_ctor_get(v___x_2461_, 0);
v_isSharedCheck_2481_ = !lean_is_exclusive(v___x_2461_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2476_ = v___x_2461_;
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_a_2474_);
lean_dec(v___x_2461_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2479_; 
if (v_isShared_2477_ == 0)
{
v___x_2479_ = v___x_2476_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_a_2474_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg___boxed(lean_object* v_e_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_){
_start:
{
lean_object* v_res_2506_; 
v_res_2506_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec(v___y_2502_);
lean_dec_ref(v___y_2501_);
lean_dec(v___y_2500_);
lean_dec_ref(v___y_2499_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec(v___y_2495_);
lean_dec(v___y_2494_);
return v_res_2506_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(lean_object* v_k_2507_, lean_object* v_v_2508_, lean_object* v_t_2509_){
_start:
{
if (lean_obj_tag(v_t_2509_) == 0)
{
lean_object* v_size_2510_; lean_object* v_k_2511_; lean_object* v_v_2512_; lean_object* v_l_2513_; lean_object* v_r_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2795_; 
v_size_2510_ = lean_ctor_get(v_t_2509_, 0);
v_k_2511_ = lean_ctor_get(v_t_2509_, 1);
v_v_2512_ = lean_ctor_get(v_t_2509_, 2);
v_l_2513_ = lean_ctor_get(v_t_2509_, 3);
v_r_2514_ = lean_ctor_get(v_t_2509_, 4);
v_isSharedCheck_2795_ = !lean_is_exclusive(v_t_2509_);
if (v_isSharedCheck_2795_ == 0)
{
v___x_2516_ = v_t_2509_;
v_isShared_2517_ = v_isSharedCheck_2795_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_r_2514_);
lean_inc(v_l_2513_);
lean_inc(v_v_2512_);
lean_inc(v_k_2511_);
lean_inc(v_size_2510_);
lean_dec(v_t_2509_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2795_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
uint8_t v___x_2518_; 
v___x_2518_ = lean_nat_dec_lt(v_k_2507_, v_k_2511_);
if (v___x_2518_ == 0)
{
uint8_t v___x_2519_; 
v___x_2519_ = lean_nat_dec_eq(v_k_2507_, v_k_2511_);
if (v___x_2519_ == 0)
{
lean_object* v_impl_2520_; lean_object* v___x_2521_; 
lean_dec(v_size_2510_);
v_impl_2520_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2507_, v_v_2508_, v_r_2514_);
v___x_2521_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_2513_) == 0)
{
lean_object* v_size_2522_; lean_object* v_size_2523_; lean_object* v_k_2524_; lean_object* v_v_2525_; lean_object* v_l_2526_; lean_object* v_r_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; uint8_t v___x_2530_; 
v_size_2522_ = lean_ctor_get(v_l_2513_, 0);
v_size_2523_ = lean_ctor_get(v_impl_2520_, 0);
v_k_2524_ = lean_ctor_get(v_impl_2520_, 1);
v_v_2525_ = lean_ctor_get(v_impl_2520_, 2);
v_l_2526_ = lean_ctor_get(v_impl_2520_, 3);
lean_inc(v_l_2526_);
v_r_2527_ = lean_ctor_get(v_impl_2520_, 4);
v___x_2528_ = lean_unsigned_to_nat(3u);
v___x_2529_ = lean_nat_mul(v___x_2528_, v_size_2522_);
v___x_2530_ = lean_nat_dec_lt(v___x_2529_, v_size_2523_);
lean_dec(v___x_2529_);
if (v___x_2530_ == 0)
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2534_; 
lean_dec(v_l_2526_);
v___x_2531_ = lean_nat_add(v___x_2521_, v_size_2522_);
v___x_2532_ = lean_nat_add(v___x_2531_, v_size_2523_);
lean_dec(v___x_2531_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_impl_2520_);
lean_ctor_set(v___x_2516_, 0, v___x_2532_);
v___x_2534_ = v___x_2516_;
goto v_reusejp_2533_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v___x_2532_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_l_2513_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v_impl_2520_);
v___x_2534_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2533_;
}
v_reusejp_2533_:
{
return v___x_2534_;
}
}
else
{
lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2599_; 
lean_inc(v_r_2527_);
lean_inc(v_v_2525_);
lean_inc(v_k_2524_);
lean_inc(v_size_2523_);
v_isSharedCheck_2599_ = !lean_is_exclusive(v_impl_2520_);
if (v_isSharedCheck_2599_ == 0)
{
lean_object* v_unused_2600_; lean_object* v_unused_2601_; lean_object* v_unused_2602_; lean_object* v_unused_2603_; lean_object* v_unused_2604_; 
v_unused_2600_ = lean_ctor_get(v_impl_2520_, 4);
lean_dec(v_unused_2600_);
v_unused_2601_ = lean_ctor_get(v_impl_2520_, 3);
lean_dec(v_unused_2601_);
v_unused_2602_ = lean_ctor_get(v_impl_2520_, 2);
lean_dec(v_unused_2602_);
v_unused_2603_ = lean_ctor_get(v_impl_2520_, 1);
lean_dec(v_unused_2603_);
v_unused_2604_ = lean_ctor_get(v_impl_2520_, 0);
lean_dec(v_unused_2604_);
v___x_2537_ = v_impl_2520_;
v_isShared_2538_ = v_isSharedCheck_2599_;
goto v_resetjp_2536_;
}
else
{
lean_dec(v_impl_2520_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2599_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
lean_object* v_size_2539_; lean_object* v_k_2540_; lean_object* v_v_2541_; lean_object* v_l_2542_; lean_object* v_r_2543_; lean_object* v_size_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
v_size_2539_ = lean_ctor_get(v_l_2526_, 0);
v_k_2540_ = lean_ctor_get(v_l_2526_, 1);
v_v_2541_ = lean_ctor_get(v_l_2526_, 2);
v_l_2542_ = lean_ctor_get(v_l_2526_, 3);
v_r_2543_ = lean_ctor_get(v_l_2526_, 4);
v_size_2544_ = lean_ctor_get(v_r_2527_, 0);
v___x_2545_ = lean_unsigned_to_nat(2u);
v___x_2546_ = lean_nat_mul(v___x_2545_, v_size_2544_);
v___x_2547_ = lean_nat_dec_lt(v_size_2539_, v___x_2546_);
lean_dec(v___x_2546_);
if (v___x_2547_ == 0)
{
lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2575_; 
lean_inc(v_r_2543_);
lean_inc(v_l_2542_);
lean_inc(v_v_2541_);
lean_inc(v_k_2540_);
v_isSharedCheck_2575_ = !lean_is_exclusive(v_l_2526_);
if (v_isSharedCheck_2575_ == 0)
{
lean_object* v_unused_2576_; lean_object* v_unused_2577_; lean_object* v_unused_2578_; lean_object* v_unused_2579_; lean_object* v_unused_2580_; 
v_unused_2576_ = lean_ctor_get(v_l_2526_, 4);
lean_dec(v_unused_2576_);
v_unused_2577_ = lean_ctor_get(v_l_2526_, 3);
lean_dec(v_unused_2577_);
v_unused_2578_ = lean_ctor_get(v_l_2526_, 2);
lean_dec(v_unused_2578_);
v_unused_2579_ = lean_ctor_get(v_l_2526_, 1);
lean_dec(v_unused_2579_);
v_unused_2580_ = lean_ctor_get(v_l_2526_, 0);
lean_dec(v_unused_2580_);
v___x_2549_ = v_l_2526_;
v_isShared_2550_ = v_isSharedCheck_2575_;
goto v_resetjp_2548_;
}
else
{
lean_dec(v_l_2526_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2575_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2565_; 
v___x_2551_ = lean_nat_add(v___x_2521_, v_size_2522_);
v___x_2552_ = lean_nat_add(v___x_2551_, v_size_2523_);
lean_dec(v_size_2523_);
if (lean_obj_tag(v_l_2542_) == 0)
{
lean_object* v_size_2573_; 
v_size_2573_ = lean_ctor_get(v_l_2542_, 0);
lean_inc(v_size_2573_);
v___y_2565_ = v_size_2573_;
goto v___jp_2564_;
}
else
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_unsigned_to_nat(0u);
v___y_2565_ = v___x_2574_;
goto v___jp_2564_;
}
v___jp_2553_:
{
lean_object* v___x_2557_; lean_object* v___x_2559_; 
v___x_2557_ = lean_nat_add(v___y_2554_, v___y_2556_);
lean_dec(v___y_2556_);
lean_dec(v___y_2554_);
if (v_isShared_2550_ == 0)
{
lean_ctor_set(v___x_2549_, 4, v_r_2527_);
lean_ctor_set(v___x_2549_, 3, v_r_2543_);
lean_ctor_set(v___x_2549_, 2, v_v_2525_);
lean_ctor_set(v___x_2549_, 1, v_k_2524_);
lean_ctor_set(v___x_2549_, 0, v___x_2557_);
v___x_2559_ = v___x_2549_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v___x_2557_);
lean_ctor_set(v_reuseFailAlloc_2563_, 1, v_k_2524_);
lean_ctor_set(v_reuseFailAlloc_2563_, 2, v_v_2525_);
lean_ctor_set(v_reuseFailAlloc_2563_, 3, v_r_2543_);
lean_ctor_set(v_reuseFailAlloc_2563_, 4, v_r_2527_);
v___x_2559_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
lean_object* v___x_2561_; 
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 4, v___x_2559_);
lean_ctor_set(v___x_2537_, 3, v___y_2555_);
lean_ctor_set(v___x_2537_, 2, v_v_2541_);
lean_ctor_set(v___x_2537_, 1, v_k_2540_);
lean_ctor_set(v___x_2537_, 0, v___x_2552_);
v___x_2561_ = v___x_2537_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v___x_2552_);
lean_ctor_set(v_reuseFailAlloc_2562_, 1, v_k_2540_);
lean_ctor_set(v_reuseFailAlloc_2562_, 2, v_v_2541_);
lean_ctor_set(v_reuseFailAlloc_2562_, 3, v___y_2555_);
lean_ctor_set(v_reuseFailAlloc_2562_, 4, v___x_2559_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
return v___x_2561_;
}
}
}
v___jp_2564_:
{
lean_object* v___x_2566_; lean_object* v___x_2568_; 
v___x_2566_ = lean_nat_add(v___x_2551_, v___y_2565_);
lean_dec(v___y_2565_);
lean_dec(v___x_2551_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_l_2542_);
lean_ctor_set(v___x_2516_, 0, v___x_2566_);
v___x_2568_ = v___x_2516_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2572_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2572_, 3, v_l_2513_);
lean_ctor_set(v_reuseFailAlloc_2572_, 4, v_l_2542_);
v___x_2568_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
lean_object* v___x_2569_; 
v___x_2569_ = lean_nat_add(v___x_2521_, v_size_2544_);
if (lean_obj_tag(v_r_2543_) == 0)
{
lean_object* v_size_2570_; 
v_size_2570_ = lean_ctor_get(v_r_2543_, 0);
lean_inc(v_size_2570_);
v___y_2554_ = v___x_2569_;
v___y_2555_ = v___x_2568_;
v___y_2556_ = v_size_2570_;
goto v___jp_2553_;
}
else
{
lean_object* v___x_2571_; 
v___x_2571_ = lean_unsigned_to_nat(0u);
v___y_2554_ = v___x_2569_;
v___y_2555_ = v___x_2568_;
v___y_2556_ = v___x_2571_;
goto v___jp_2553_;
}
}
}
}
}
else
{
lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2585_; 
lean_del_object(v___x_2516_);
v___x_2581_ = lean_nat_add(v___x_2521_, v_size_2522_);
v___x_2582_ = lean_nat_add(v___x_2581_, v_size_2523_);
lean_dec(v_size_2523_);
v___x_2583_ = lean_nat_add(v___x_2581_, v_size_2539_);
lean_dec(v___x_2581_);
lean_inc_ref(v_l_2513_);
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 4, v_l_2526_);
lean_ctor_set(v___x_2537_, 3, v_l_2513_);
lean_ctor_set(v___x_2537_, 2, v_v_2512_);
lean_ctor_set(v___x_2537_, 1, v_k_2511_);
lean_ctor_set(v___x_2537_, 0, v___x_2583_);
v___x_2585_ = v___x_2537_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2583_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2598_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2598_, 3, v_l_2513_);
lean_ctor_set(v_reuseFailAlloc_2598_, 4, v_l_2526_);
v___x_2585_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2592_; 
v_isSharedCheck_2592_ = !lean_is_exclusive(v_l_2513_);
if (v_isSharedCheck_2592_ == 0)
{
lean_object* v_unused_2593_; lean_object* v_unused_2594_; lean_object* v_unused_2595_; lean_object* v_unused_2596_; lean_object* v_unused_2597_; 
v_unused_2593_ = lean_ctor_get(v_l_2513_, 4);
lean_dec(v_unused_2593_);
v_unused_2594_ = lean_ctor_get(v_l_2513_, 3);
lean_dec(v_unused_2594_);
v_unused_2595_ = lean_ctor_get(v_l_2513_, 2);
lean_dec(v_unused_2595_);
v_unused_2596_ = lean_ctor_get(v_l_2513_, 1);
lean_dec(v_unused_2596_);
v_unused_2597_ = lean_ctor_get(v_l_2513_, 0);
lean_dec(v_unused_2597_);
v___x_2587_ = v_l_2513_;
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
else
{
lean_dec(v_l_2513_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2590_; 
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 4, v_r_2527_);
lean_ctor_set(v___x_2587_, 3, v___x_2585_);
lean_ctor_set(v___x_2587_, 2, v_v_2525_);
lean_ctor_set(v___x_2587_, 1, v_k_2524_);
lean_ctor_set(v___x_2587_, 0, v___x_2582_);
v___x_2590_ = v___x_2587_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2582_);
lean_ctor_set(v_reuseFailAlloc_2591_, 1, v_k_2524_);
lean_ctor_set(v_reuseFailAlloc_2591_, 2, v_v_2525_);
lean_ctor_set(v_reuseFailAlloc_2591_, 3, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2591_, 4, v_r_2527_);
v___x_2590_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
return v___x_2590_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2605_; 
v_l_2605_ = lean_ctor_get(v_impl_2520_, 3);
lean_inc(v_l_2605_);
if (lean_obj_tag(v_l_2605_) == 0)
{
lean_object* v_r_2606_; lean_object* v_k_2607_; lean_object* v_v_2608_; lean_object* v___x_2610_; uint8_t v_isShared_2611_; uint8_t v_isSharedCheck_2631_; 
v_r_2606_ = lean_ctor_get(v_impl_2520_, 4);
v_k_2607_ = lean_ctor_get(v_impl_2520_, 1);
v_v_2608_ = lean_ctor_get(v_impl_2520_, 2);
v_isSharedCheck_2631_ = !lean_is_exclusive(v_impl_2520_);
if (v_isSharedCheck_2631_ == 0)
{
lean_object* v_unused_2632_; lean_object* v_unused_2633_; 
v_unused_2632_ = lean_ctor_get(v_impl_2520_, 3);
lean_dec(v_unused_2632_);
v_unused_2633_ = lean_ctor_get(v_impl_2520_, 0);
lean_dec(v_unused_2633_);
v___x_2610_ = v_impl_2520_;
v_isShared_2611_ = v_isSharedCheck_2631_;
goto v_resetjp_2609_;
}
else
{
lean_inc(v_r_2606_);
lean_inc(v_v_2608_);
lean_inc(v_k_2607_);
lean_dec(v_impl_2520_);
v___x_2610_ = lean_box(0);
v_isShared_2611_ = v_isSharedCheck_2631_;
goto v_resetjp_2609_;
}
v_resetjp_2609_:
{
lean_object* v_k_2612_; lean_object* v_v_2613_; lean_object* v___x_2615_; uint8_t v_isShared_2616_; uint8_t v_isSharedCheck_2627_; 
v_k_2612_ = lean_ctor_get(v_l_2605_, 1);
v_v_2613_ = lean_ctor_get(v_l_2605_, 2);
v_isSharedCheck_2627_ = !lean_is_exclusive(v_l_2605_);
if (v_isSharedCheck_2627_ == 0)
{
lean_object* v_unused_2628_; lean_object* v_unused_2629_; lean_object* v_unused_2630_; 
v_unused_2628_ = lean_ctor_get(v_l_2605_, 4);
lean_dec(v_unused_2628_);
v_unused_2629_ = lean_ctor_get(v_l_2605_, 3);
lean_dec(v_unused_2629_);
v_unused_2630_ = lean_ctor_get(v_l_2605_, 0);
lean_dec(v_unused_2630_);
v___x_2615_ = v_l_2605_;
v_isShared_2616_ = v_isSharedCheck_2627_;
goto v_resetjp_2614_;
}
else
{
lean_inc(v_v_2613_);
lean_inc(v_k_2612_);
lean_dec(v_l_2605_);
v___x_2615_ = lean_box(0);
v_isShared_2616_ = v_isSharedCheck_2627_;
goto v_resetjp_2614_;
}
v_resetjp_2614_:
{
lean_object* v___x_2617_; lean_object* v___x_2619_; 
v___x_2617_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2606_, 2);
if (v_isShared_2616_ == 0)
{
lean_ctor_set(v___x_2615_, 4, v_r_2606_);
lean_ctor_set(v___x_2615_, 3, v_r_2606_);
lean_ctor_set(v___x_2615_, 2, v_v_2512_);
lean_ctor_set(v___x_2615_, 1, v_k_2511_);
lean_ctor_set(v___x_2615_, 0, v___x_2521_);
v___x_2619_ = v___x_2615_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2626_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2626_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2626_, 3, v_r_2606_);
lean_ctor_set(v_reuseFailAlloc_2626_, 4, v_r_2606_);
v___x_2619_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
lean_object* v___x_2621_; 
lean_inc(v_r_2606_);
if (v_isShared_2611_ == 0)
{
lean_ctor_set(v___x_2610_, 3, v_r_2606_);
lean_ctor_set(v___x_2610_, 0, v___x_2521_);
v___x_2621_ = v___x_2610_;
goto v_reusejp_2620_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_k_2607_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v_v_2608_);
lean_ctor_set(v_reuseFailAlloc_2625_, 3, v_r_2606_);
lean_ctor_set(v_reuseFailAlloc_2625_, 4, v_r_2606_);
v___x_2621_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2620_;
}
v_reusejp_2620_:
{
lean_object* v___x_2623_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v___x_2621_);
lean_ctor_set(v___x_2516_, 3, v___x_2619_);
lean_ctor_set(v___x_2516_, 2, v_v_2613_);
lean_ctor_set(v___x_2516_, 1, v_k_2612_);
lean_ctor_set(v___x_2516_, 0, v___x_2617_);
v___x_2623_ = v___x_2516_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v___x_2617_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v_k_2612_);
lean_ctor_set(v_reuseFailAlloc_2624_, 2, v_v_2613_);
lean_ctor_set(v_reuseFailAlloc_2624_, 3, v___x_2619_);
lean_ctor_set(v_reuseFailAlloc_2624_, 4, v___x_2621_);
v___x_2623_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
return v___x_2623_;
}
}
}
}
}
}
else
{
lean_object* v_r_2634_; 
v_r_2634_ = lean_ctor_get(v_impl_2520_, 4);
lean_inc(v_r_2634_);
if (lean_obj_tag(v_r_2634_) == 0)
{
lean_object* v_k_2635_; lean_object* v_v_2636_; lean_object* v___x_2638_; uint8_t v_isShared_2639_; uint8_t v_isSharedCheck_2647_; 
v_k_2635_ = lean_ctor_get(v_impl_2520_, 1);
v_v_2636_ = lean_ctor_get(v_impl_2520_, 2);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_impl_2520_);
if (v_isSharedCheck_2647_ == 0)
{
lean_object* v_unused_2648_; lean_object* v_unused_2649_; lean_object* v_unused_2650_; 
v_unused_2648_ = lean_ctor_get(v_impl_2520_, 4);
lean_dec(v_unused_2648_);
v_unused_2649_ = lean_ctor_get(v_impl_2520_, 3);
lean_dec(v_unused_2649_);
v_unused_2650_ = lean_ctor_get(v_impl_2520_, 0);
lean_dec(v_unused_2650_);
v___x_2638_ = v_impl_2520_;
v_isShared_2639_ = v_isSharedCheck_2647_;
goto v_resetjp_2637_;
}
else
{
lean_inc(v_v_2636_);
lean_inc(v_k_2635_);
lean_dec(v_impl_2520_);
v___x_2638_ = lean_box(0);
v_isShared_2639_ = v_isSharedCheck_2647_;
goto v_resetjp_2637_;
}
v_resetjp_2637_:
{
lean_object* v___x_2640_; lean_object* v___x_2642_; 
v___x_2640_ = lean_unsigned_to_nat(3u);
if (v_isShared_2639_ == 0)
{
lean_ctor_set(v___x_2638_, 4, v_l_2605_);
lean_ctor_set(v___x_2638_, 2, v_v_2512_);
lean_ctor_set(v___x_2638_, 1, v_k_2511_);
lean_ctor_set(v___x_2638_, 0, v___x_2521_);
v___x_2642_ = v___x_2638_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2646_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2646_, 3, v_l_2605_);
lean_ctor_set(v_reuseFailAlloc_2646_, 4, v_l_2605_);
v___x_2642_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
lean_object* v___x_2644_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_r_2634_);
lean_ctor_set(v___x_2516_, 3, v___x_2642_);
lean_ctor_set(v___x_2516_, 2, v_v_2636_);
lean_ctor_set(v___x_2516_, 1, v_k_2635_);
lean_ctor_set(v___x_2516_, 0, v___x_2640_);
v___x_2644_ = v___x_2516_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v_k_2635_);
lean_ctor_set(v_reuseFailAlloc_2645_, 2, v_v_2636_);
lean_ctor_set(v_reuseFailAlloc_2645_, 3, v___x_2642_);
lean_ctor_set(v_reuseFailAlloc_2645_, 4, v_r_2634_);
v___x_2644_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
return v___x_2644_;
}
}
}
}
else
{
lean_object* v___x_2651_; lean_object* v___x_2653_; 
v___x_2651_ = lean_unsigned_to_nat(2u);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_impl_2520_);
lean_ctor_set(v___x_2516_, 3, v_r_2634_);
lean_ctor_set(v___x_2516_, 0, v___x_2651_);
v___x_2653_ = v___x_2516_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2651_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2654_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2654_, 3, v_r_2634_);
lean_ctor_set(v_reuseFailAlloc_2654_, 4, v_impl_2520_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
}
}
}
else
{
lean_object* v___x_2656_; 
lean_dec(v_v_2512_);
lean_dec(v_k_2511_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 2, v_v_2508_);
lean_ctor_set(v___x_2516_, 1, v_k_2507_);
v___x_2656_ = v___x_2516_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v_size_2510_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_k_2507_);
lean_ctor_set(v_reuseFailAlloc_2657_, 2, v_v_2508_);
lean_ctor_set(v_reuseFailAlloc_2657_, 3, v_l_2513_);
lean_ctor_set(v_reuseFailAlloc_2657_, 4, v_r_2514_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
else
{
lean_object* v_impl_2658_; lean_object* v___x_2659_; 
lean_dec(v_size_2510_);
v_impl_2658_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_2507_, v_v_2508_, v_l_2513_);
v___x_2659_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_2514_) == 0)
{
lean_object* v_size_2660_; lean_object* v_size_2661_; lean_object* v_k_2662_; lean_object* v_v_2663_; lean_object* v_l_2664_; lean_object* v_r_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; 
v_size_2660_ = lean_ctor_get(v_r_2514_, 0);
v_size_2661_ = lean_ctor_get(v_impl_2658_, 0);
v_k_2662_ = lean_ctor_get(v_impl_2658_, 1);
v_v_2663_ = lean_ctor_get(v_impl_2658_, 2);
v_l_2664_ = lean_ctor_get(v_impl_2658_, 3);
v_r_2665_ = lean_ctor_get(v_impl_2658_, 4);
lean_inc(v_r_2665_);
v___x_2666_ = lean_unsigned_to_nat(3u);
v___x_2667_ = lean_nat_mul(v___x_2666_, v_size_2660_);
v___x_2668_ = lean_nat_dec_lt(v___x_2667_, v_size_2661_);
lean_dec(v___x_2667_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2672_; 
lean_dec(v_r_2665_);
v___x_2669_ = lean_nat_add(v___x_2659_, v_size_2661_);
v___x_2670_ = lean_nat_add(v___x_2669_, v_size_2660_);
lean_dec(v___x_2669_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 3, v_impl_2658_);
lean_ctor_set(v___x_2516_, 0, v___x_2670_);
v___x_2672_ = v___x_2516_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2670_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2673_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2673_, 3, v_impl_2658_);
lean_ctor_set(v_reuseFailAlloc_2673_, 4, v_r_2514_);
v___x_2672_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
return v___x_2672_;
}
}
else
{
lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2739_; 
lean_inc(v_l_2664_);
lean_inc(v_v_2663_);
lean_inc(v_k_2662_);
lean_inc(v_size_2661_);
v_isSharedCheck_2739_ = !lean_is_exclusive(v_impl_2658_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; lean_object* v_unused_2741_; lean_object* v_unused_2742_; lean_object* v_unused_2743_; lean_object* v_unused_2744_; 
v_unused_2740_ = lean_ctor_get(v_impl_2658_, 4);
lean_dec(v_unused_2740_);
v_unused_2741_ = lean_ctor_get(v_impl_2658_, 3);
lean_dec(v_unused_2741_);
v_unused_2742_ = lean_ctor_get(v_impl_2658_, 2);
lean_dec(v_unused_2742_);
v_unused_2743_ = lean_ctor_get(v_impl_2658_, 1);
lean_dec(v_unused_2743_);
v_unused_2744_ = lean_ctor_get(v_impl_2658_, 0);
lean_dec(v_unused_2744_);
v___x_2675_ = v_impl_2658_;
v_isShared_2676_ = v_isSharedCheck_2739_;
goto v_resetjp_2674_;
}
else
{
lean_dec(v_impl_2658_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2739_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v_size_2677_; lean_object* v_size_2678_; lean_object* v_k_2679_; lean_object* v_v_2680_; lean_object* v_l_2681_; lean_object* v_r_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; uint8_t v___x_2685_; 
v_size_2677_ = lean_ctor_get(v_l_2664_, 0);
v_size_2678_ = lean_ctor_get(v_r_2665_, 0);
v_k_2679_ = lean_ctor_get(v_r_2665_, 1);
v_v_2680_ = lean_ctor_get(v_r_2665_, 2);
v_l_2681_ = lean_ctor_get(v_r_2665_, 3);
v_r_2682_ = lean_ctor_get(v_r_2665_, 4);
v___x_2683_ = lean_unsigned_to_nat(2u);
v___x_2684_ = lean_nat_mul(v___x_2683_, v_size_2677_);
v___x_2685_ = lean_nat_dec_lt(v_size_2678_, v___x_2684_);
lean_dec(v___x_2684_);
if (v___x_2685_ == 0)
{
lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2714_; 
lean_inc(v_r_2682_);
lean_inc(v_l_2681_);
lean_inc(v_v_2680_);
lean_inc(v_k_2679_);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_r_2665_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; lean_object* v_unused_2716_; lean_object* v_unused_2717_; lean_object* v_unused_2718_; lean_object* v_unused_2719_; 
v_unused_2715_ = lean_ctor_get(v_r_2665_, 4);
lean_dec(v_unused_2715_);
v_unused_2716_ = lean_ctor_get(v_r_2665_, 3);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_r_2665_, 2);
lean_dec(v_unused_2717_);
v_unused_2718_ = lean_ctor_get(v_r_2665_, 1);
lean_dec(v_unused_2718_);
v_unused_2719_ = lean_ctor_get(v_r_2665_, 0);
lean_dec(v_unused_2719_);
v___x_2687_ = v_r_2665_;
v_isShared_2688_ = v_isSharedCheck_2714_;
goto v_resetjp_2686_;
}
else
{
lean_dec(v_r_2665_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2714_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___x_2702_; lean_object* v___y_2704_; 
v___x_2689_ = lean_nat_add(v___x_2659_, v_size_2661_);
lean_dec(v_size_2661_);
v___x_2690_ = lean_nat_add(v___x_2689_, v_size_2660_);
lean_dec(v___x_2689_);
v___x_2702_ = lean_nat_add(v___x_2659_, v_size_2677_);
if (lean_obj_tag(v_l_2681_) == 0)
{
lean_object* v_size_2712_; 
v_size_2712_ = lean_ctor_get(v_l_2681_, 0);
lean_inc(v_size_2712_);
v___y_2704_ = v_size_2712_;
goto v___jp_2703_;
}
else
{
lean_object* v___x_2713_; 
v___x_2713_ = lean_unsigned_to_nat(0u);
v___y_2704_ = v___x_2713_;
goto v___jp_2703_;
}
v___jp_2691_:
{
lean_object* v___x_2695_; lean_object* v___x_2697_; 
v___x_2695_ = lean_nat_add(v___y_2693_, v___y_2694_);
lean_dec(v___y_2694_);
lean_dec(v___y_2693_);
if (v_isShared_2688_ == 0)
{
lean_ctor_set(v___x_2687_, 4, v_r_2514_);
lean_ctor_set(v___x_2687_, 3, v_r_2682_);
lean_ctor_set(v___x_2687_, 2, v_v_2512_);
lean_ctor_set(v___x_2687_, 1, v_k_2511_);
lean_ctor_set(v___x_2687_, 0, v___x_2695_);
v___x_2697_ = v___x_2687_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v___x_2695_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2701_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2701_, 3, v_r_2682_);
lean_ctor_set(v_reuseFailAlloc_2701_, 4, v_r_2514_);
v___x_2697_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
lean_object* v___x_2699_; 
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 4, v___x_2697_);
lean_ctor_set(v___x_2675_, 3, v___y_2692_);
lean_ctor_set(v___x_2675_, 2, v_v_2680_);
lean_ctor_set(v___x_2675_, 1, v_k_2679_);
lean_ctor_set(v___x_2675_, 0, v___x_2690_);
v___x_2699_ = v___x_2675_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v___x_2690_);
lean_ctor_set(v_reuseFailAlloc_2700_, 1, v_k_2679_);
lean_ctor_set(v_reuseFailAlloc_2700_, 2, v_v_2680_);
lean_ctor_set(v_reuseFailAlloc_2700_, 3, v___y_2692_);
lean_ctor_set(v_reuseFailAlloc_2700_, 4, v___x_2697_);
v___x_2699_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
return v___x_2699_;
}
}
}
v___jp_2703_:
{
lean_object* v___x_2705_; lean_object* v___x_2707_; 
v___x_2705_ = lean_nat_add(v___x_2702_, v___y_2704_);
lean_dec(v___y_2704_);
lean_dec(v___x_2702_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_l_2681_);
lean_ctor_set(v___x_2516_, 3, v_l_2664_);
lean_ctor_set(v___x_2516_, 2, v_v_2663_);
lean_ctor_set(v___x_2516_, 1, v_k_2662_);
lean_ctor_set(v___x_2516_, 0, v___x_2705_);
v___x_2707_ = v___x_2516_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v___x_2705_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v_k_2662_);
lean_ctor_set(v_reuseFailAlloc_2711_, 2, v_v_2663_);
lean_ctor_set(v_reuseFailAlloc_2711_, 3, v_l_2664_);
lean_ctor_set(v_reuseFailAlloc_2711_, 4, v_l_2681_);
v___x_2707_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
lean_object* v___x_2708_; 
v___x_2708_ = lean_nat_add(v___x_2659_, v_size_2660_);
if (lean_obj_tag(v_r_2682_) == 0)
{
lean_object* v_size_2709_; 
v_size_2709_ = lean_ctor_get(v_r_2682_, 0);
lean_inc(v_size_2709_);
v___y_2692_ = v___x_2707_;
v___y_2693_ = v___x_2708_;
v___y_2694_ = v_size_2709_;
goto v___jp_2691_;
}
else
{
lean_object* v___x_2710_; 
v___x_2710_ = lean_unsigned_to_nat(0u);
v___y_2692_ = v___x_2707_;
v___y_2693_ = v___x_2708_;
v___y_2694_ = v___x_2710_;
goto v___jp_2691_;
}
}
}
}
}
else
{
lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2725_; 
lean_del_object(v___x_2516_);
v___x_2720_ = lean_nat_add(v___x_2659_, v_size_2661_);
lean_dec(v_size_2661_);
v___x_2721_ = lean_nat_add(v___x_2720_, v_size_2660_);
lean_dec(v___x_2720_);
v___x_2722_ = lean_nat_add(v___x_2659_, v_size_2660_);
v___x_2723_ = lean_nat_add(v___x_2722_, v_size_2678_);
lean_dec(v___x_2722_);
lean_inc_ref(v_r_2514_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 4, v_r_2514_);
lean_ctor_set(v___x_2675_, 3, v_r_2665_);
lean_ctor_set(v___x_2675_, 2, v_v_2512_);
lean_ctor_set(v___x_2675_, 1, v_k_2511_);
lean_ctor_set(v___x_2675_, 0, v___x_2723_);
v___x_2725_ = v___x_2675_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v___x_2723_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_r_2665_);
lean_ctor_set(v_reuseFailAlloc_2738_, 4, v_r_2514_);
v___x_2725_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
lean_object* v___x_2727_; uint8_t v_isShared_2728_; uint8_t v_isSharedCheck_2732_; 
v_isSharedCheck_2732_ = !lean_is_exclusive(v_r_2514_);
if (v_isSharedCheck_2732_ == 0)
{
lean_object* v_unused_2733_; lean_object* v_unused_2734_; lean_object* v_unused_2735_; lean_object* v_unused_2736_; lean_object* v_unused_2737_; 
v_unused_2733_ = lean_ctor_get(v_r_2514_, 4);
lean_dec(v_unused_2733_);
v_unused_2734_ = lean_ctor_get(v_r_2514_, 3);
lean_dec(v_unused_2734_);
v_unused_2735_ = lean_ctor_get(v_r_2514_, 2);
lean_dec(v_unused_2735_);
v_unused_2736_ = lean_ctor_get(v_r_2514_, 1);
lean_dec(v_unused_2736_);
v_unused_2737_ = lean_ctor_get(v_r_2514_, 0);
lean_dec(v_unused_2737_);
v___x_2727_ = v_r_2514_;
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
else
{
lean_dec(v_r_2514_);
v___x_2727_ = lean_box(0);
v_isShared_2728_ = v_isSharedCheck_2732_;
goto v_resetjp_2726_;
}
v_resetjp_2726_:
{
lean_object* v___x_2730_; 
if (v_isShared_2728_ == 0)
{
lean_ctor_set(v___x_2727_, 4, v___x_2725_);
lean_ctor_set(v___x_2727_, 3, v_l_2664_);
lean_ctor_set(v___x_2727_, 2, v_v_2663_);
lean_ctor_set(v___x_2727_, 1, v_k_2662_);
lean_ctor_set(v___x_2727_, 0, v___x_2721_);
v___x_2730_ = v___x_2727_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v___x_2721_);
lean_ctor_set(v_reuseFailAlloc_2731_, 1, v_k_2662_);
lean_ctor_set(v_reuseFailAlloc_2731_, 2, v_v_2663_);
lean_ctor_set(v_reuseFailAlloc_2731_, 3, v_l_2664_);
lean_ctor_set(v_reuseFailAlloc_2731_, 4, v___x_2725_);
v___x_2730_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
return v___x_2730_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2745_; 
v_l_2745_ = lean_ctor_get(v_impl_2658_, 3);
if (lean_obj_tag(v_l_2745_) == 0)
{
lean_object* v_r_2746_; lean_object* v_k_2747_; lean_object* v_v_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2759_; 
lean_inc_ref(v_l_2745_);
v_r_2746_ = lean_ctor_get(v_impl_2658_, 4);
v_k_2747_ = lean_ctor_get(v_impl_2658_, 1);
v_v_2748_ = lean_ctor_get(v_impl_2658_, 2);
v_isSharedCheck_2759_ = !lean_is_exclusive(v_impl_2658_);
if (v_isSharedCheck_2759_ == 0)
{
lean_object* v_unused_2760_; lean_object* v_unused_2761_; 
v_unused_2760_ = lean_ctor_get(v_impl_2658_, 3);
lean_dec(v_unused_2760_);
v_unused_2761_ = lean_ctor_get(v_impl_2658_, 0);
lean_dec(v_unused_2761_);
v___x_2750_ = v_impl_2658_;
v_isShared_2751_ = v_isSharedCheck_2759_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_r_2746_);
lean_inc(v_v_2748_);
lean_inc(v_k_2747_);
lean_dec(v_impl_2658_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2759_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2752_; lean_object* v___x_2754_; 
v___x_2752_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2746_);
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 3, v_r_2746_);
lean_ctor_set(v___x_2750_, 2, v_v_2512_);
lean_ctor_set(v___x_2750_, 1, v_k_2511_);
lean_ctor_set(v___x_2750_, 0, v___x_2659_);
v___x_2754_ = v___x_2750_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v___x_2659_);
lean_ctor_set(v_reuseFailAlloc_2758_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2758_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2758_, 3, v_r_2746_);
lean_ctor_set(v_reuseFailAlloc_2758_, 4, v_r_2746_);
v___x_2754_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
lean_object* v___x_2756_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v___x_2754_);
lean_ctor_set(v___x_2516_, 3, v_l_2745_);
lean_ctor_set(v___x_2516_, 2, v_v_2748_);
lean_ctor_set(v___x_2516_, 1, v_k_2747_);
lean_ctor_set(v___x_2516_, 0, v___x_2752_);
v___x_2756_ = v___x_2516_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2757_, 1, v_k_2747_);
lean_ctor_set(v_reuseFailAlloc_2757_, 2, v_v_2748_);
lean_ctor_set(v_reuseFailAlloc_2757_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2757_, 4, v___x_2754_);
v___x_2756_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
return v___x_2756_;
}
}
}
}
else
{
lean_object* v_r_2762_; 
v_r_2762_ = lean_ctor_get(v_impl_2658_, 4);
lean_inc(v_r_2762_);
if (lean_obj_tag(v_r_2762_) == 0)
{
lean_object* v_k_2763_; lean_object* v_v_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2787_; 
lean_inc(v_l_2745_);
v_k_2763_ = lean_ctor_get(v_impl_2658_, 1);
v_v_2764_ = lean_ctor_get(v_impl_2658_, 2);
v_isSharedCheck_2787_ = !lean_is_exclusive(v_impl_2658_);
if (v_isSharedCheck_2787_ == 0)
{
lean_object* v_unused_2788_; lean_object* v_unused_2789_; lean_object* v_unused_2790_; 
v_unused_2788_ = lean_ctor_get(v_impl_2658_, 4);
lean_dec(v_unused_2788_);
v_unused_2789_ = lean_ctor_get(v_impl_2658_, 3);
lean_dec(v_unused_2789_);
v_unused_2790_ = lean_ctor_get(v_impl_2658_, 0);
lean_dec(v_unused_2790_);
v___x_2766_ = v_impl_2658_;
v_isShared_2767_ = v_isSharedCheck_2787_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_v_2764_);
lean_inc(v_k_2763_);
lean_dec(v_impl_2658_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2787_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v_k_2768_; lean_object* v_v_2769_; lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2783_; 
v_k_2768_ = lean_ctor_get(v_r_2762_, 1);
v_v_2769_ = lean_ctor_get(v_r_2762_, 2);
v_isSharedCheck_2783_ = !lean_is_exclusive(v_r_2762_);
if (v_isSharedCheck_2783_ == 0)
{
lean_object* v_unused_2784_; lean_object* v_unused_2785_; lean_object* v_unused_2786_; 
v_unused_2784_ = lean_ctor_get(v_r_2762_, 4);
lean_dec(v_unused_2784_);
v_unused_2785_ = lean_ctor_get(v_r_2762_, 3);
lean_dec(v_unused_2785_);
v_unused_2786_ = lean_ctor_get(v_r_2762_, 0);
lean_dec(v_unused_2786_);
v___x_2771_ = v_r_2762_;
v_isShared_2772_ = v_isSharedCheck_2783_;
goto v_resetjp_2770_;
}
else
{
lean_inc(v_v_2769_);
lean_inc(v_k_2768_);
lean_dec(v_r_2762_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2783_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v___x_2773_; lean_object* v___x_2775_; 
v___x_2773_ = lean_unsigned_to_nat(3u);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 4, v_l_2745_);
lean_ctor_set(v___x_2771_, 3, v_l_2745_);
lean_ctor_set(v___x_2771_, 2, v_v_2764_);
lean_ctor_set(v___x_2771_, 1, v_k_2763_);
lean_ctor_set(v___x_2771_, 0, v___x_2659_);
v___x_2775_ = v___x_2771_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2659_);
lean_ctor_set(v_reuseFailAlloc_2782_, 1, v_k_2763_);
lean_ctor_set(v_reuseFailAlloc_2782_, 2, v_v_2764_);
lean_ctor_set(v_reuseFailAlloc_2782_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2782_, 4, v_l_2745_);
v___x_2775_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
lean_object* v___x_2777_; 
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 4, v_l_2745_);
lean_ctor_set(v___x_2766_, 2, v_v_2512_);
lean_ctor_set(v___x_2766_, 1, v_k_2511_);
lean_ctor_set(v___x_2766_, 0, v___x_2659_);
v___x_2777_ = v___x_2766_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v___x_2659_);
lean_ctor_set(v_reuseFailAlloc_2781_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2781_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2781_, 3, v_l_2745_);
lean_ctor_set(v_reuseFailAlloc_2781_, 4, v_l_2745_);
v___x_2777_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
lean_object* v___x_2779_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v___x_2777_);
lean_ctor_set(v___x_2516_, 3, v___x_2775_);
lean_ctor_set(v___x_2516_, 2, v_v_2769_);
lean_ctor_set(v___x_2516_, 1, v_k_2768_);
lean_ctor_set(v___x_2516_, 0, v___x_2773_);
v___x_2779_ = v___x_2516_;
goto v_reusejp_2778_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v_k_2768_);
lean_ctor_set(v_reuseFailAlloc_2780_, 2, v_v_2769_);
lean_ctor_set(v_reuseFailAlloc_2780_, 3, v___x_2775_);
lean_ctor_set(v_reuseFailAlloc_2780_, 4, v___x_2777_);
v___x_2779_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2778_;
}
v_reusejp_2778_:
{
return v___x_2779_;
}
}
}
}
}
}
else
{
lean_object* v___x_2791_; lean_object* v___x_2793_; 
v___x_2791_ = lean_unsigned_to_nat(2u);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 4, v_r_2762_);
lean_ctor_set(v___x_2516_, 3, v_impl_2658_);
lean_ctor_set(v___x_2516_, 0, v___x_2791_);
v___x_2793_ = v___x_2516_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v___x_2791_);
lean_ctor_set(v_reuseFailAlloc_2794_, 1, v_k_2511_);
lean_ctor_set(v_reuseFailAlloc_2794_, 2, v_v_2512_);
lean_ctor_set(v_reuseFailAlloc_2794_, 3, v_impl_2658_);
lean_ctor_set(v_reuseFailAlloc_2794_, 4, v_r_2762_);
v___x_2793_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
return v___x_2793_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = lean_unsigned_to_nat(1u);
v___x_2797_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2796_);
lean_ctor_set(v___x_2797_, 1, v_k_2507_);
lean_ctor_set(v___x_2797_, 2, v_v_2508_);
lean_ctor_set(v___x_2797_, 3, v_t_2509_);
lean_ctor_set(v___x_2797_, 4, v_t_2509_);
return v___x_2797_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(lean_object* v_e_2798_, lean_object* v_a_2799_, lean_object* v_a_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_getAtom_x3f___redArg(v_e_2798_, v_a_2807_);
if (lean_obj_tag(v___x_2811_) == 0)
{
lean_object* v_a_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2942_; 
v_a_2812_ = lean_ctor_get(v___x_2811_, 0);
v_isSharedCheck_2942_ = !lean_is_exclusive(v___x_2811_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2814_ = v___x_2811_;
v_isShared_2815_ = v_isSharedCheck_2942_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_a_2812_);
lean_dec(v___x_2811_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2942_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
if (lean_obj_tag(v_a_2812_) == 1)
{
lean_object* v_val_2816_; lean_object* v_a_2817_; lean_object* v_b_2818_; uint8_t v_isEq_2819_; uint8_t v_isNat_2820_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v_fst_2846_; lean_object* v_snd_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; 
v_val_2816_ = lean_ctor_get(v_a_2812_, 0);
lean_inc(v_val_2816_);
lean_dec_ref_known(v_a_2812_, 1);
v_a_2817_ = lean_ctor_get(v_val_2816_, 0);
lean_inc_ref(v_a_2817_);
v_b_2818_ = lean_ctor_get(v_val_2816_, 1);
lean_inc_ref(v_b_2818_);
v_isEq_2819_ = lean_ctor_get_uint8(v_val_2816_, sizeof(void*)*2);
v_isNat_2820_ = lean_ctor_get_uint8(v_val_2816_, sizeof(void*)*2 + 1);
lean_dec(v_val_2816_);
if (v_isNat_2820_ == 0)
{
v_fst_2846_ = v_a_2817_;
v_snd_2847_ = v_b_2818_;
v___y_2848_ = v_a_2799_;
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
goto v___jp_2845_;
}
else
{
lean_object* v___x_2898_; 
v___x_2898_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_a_2817_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_);
if (lean_obj_tag(v___x_2898_) == 0)
{
lean_object* v_a_2899_; lean_object* v___x_2900_; 
v_a_2899_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_a_2899_);
lean_dec_ref_known(v___x_2898_, 1);
v___x_2900_ = l_Lean_Meta_Sym_shareCommon(v_a_2899_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_);
if (lean_obj_tag(v___x_2900_) == 0)
{
lean_object* v_a_2901_; lean_object* v___x_2902_; 
v_a_2901_ = lean_ctor_get(v___x_2900_, 0);
lean_inc(v_a_2901_);
lean_dec_ref_known(v___x_2900_, 1);
v___x_2902_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_b_2818_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_);
if (lean_obj_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; lean_object* v___x_2904_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_a_2903_);
lean_dec_ref_known(v___x_2902_, 1);
v___x_2904_ = l_Lean_Meta_Sym_shareCommon(v_a_2903_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_, v_a_2809_);
if (lean_obj_tag(v___x_2904_) == 0)
{
lean_object* v_a_2905_; 
v_a_2905_ = lean_ctor_get(v___x_2904_, 0);
lean_inc(v_a_2905_);
lean_dec_ref_known(v___x_2904_, 1);
v_fst_2846_ = v_a_2901_;
v_snd_2847_ = v_a_2905_;
v___y_2848_ = v_a_2799_;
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
goto v___jp_2845_;
}
else
{
lean_object* v_a_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2913_; 
lean_dec(v_a_2901_);
lean_del_object(v___x_2814_);
v_a_2906_ = lean_ctor_get(v___x_2904_, 0);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2904_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2908_ = v___x_2904_;
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_a_2906_);
lean_dec(v___x_2904_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___x_2911_; 
if (v_isShared_2909_ == 0)
{
v___x_2911_ = v___x_2908_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_a_2906_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
}
else
{
lean_object* v_a_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2921_; 
lean_dec(v_a_2901_);
lean_del_object(v___x_2814_);
v_a_2914_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2921_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2921_ == 0)
{
v___x_2916_ = v___x_2902_;
v_isShared_2917_ = v_isSharedCheck_2921_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_a_2914_);
lean_dec(v___x_2902_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2921_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v___x_2919_; 
if (v_isShared_2917_ == 0)
{
v___x_2919_ = v___x_2916_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2920_; 
v_reuseFailAlloc_2920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2920_, 0, v_a_2914_);
v___x_2919_ = v_reuseFailAlloc_2920_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
return v___x_2919_;
}
}
}
}
else
{
lean_object* v_a_2922_; lean_object* v___x_2924_; uint8_t v_isShared_2925_; uint8_t v_isSharedCheck_2929_; 
lean_dec_ref(v_b_2818_);
lean_del_object(v___x_2814_);
v_a_2922_ = lean_ctor_get(v___x_2900_, 0);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___x_2900_);
if (v_isSharedCheck_2929_ == 0)
{
v___x_2924_ = v___x_2900_;
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
else
{
lean_inc(v_a_2922_);
lean_dec(v___x_2900_);
v___x_2924_ = lean_box(0);
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
v_resetjp_2923_:
{
lean_object* v___x_2927_; 
if (v_isShared_2925_ == 0)
{
v___x_2927_ = v___x_2924_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v_a_2922_);
v___x_2927_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
return v___x_2927_;
}
}
}
}
else
{
lean_object* v_a_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2937_; 
lean_dec_ref(v_b_2818_);
lean_del_object(v___x_2814_);
v_a_2930_ = lean_ctor_get(v___x_2898_, 0);
v_isSharedCheck_2937_ = !lean_is_exclusive(v___x_2898_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2932_ = v___x_2898_;
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_a_2930_);
lean_dec(v___x_2898_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
lean_object* v___x_2935_; 
if (v_isShared_2933_ == 0)
{
v___x_2935_ = v___x_2932_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_a_2930_);
v___x_2935_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
return v___x_2935_;
}
}
}
}
v___jp_2821_:
{
if (v_isEq_2819_ == 0)
{
lean_object* v___x_2826_; 
lean_dec_ref(v___y_2823_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 0, v___y_2824_);
v___x_2826_ = v___x_2814_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2827_; 
v_reuseFailAlloc_2827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2827_, 0, v___y_2824_);
v___x_2826_ = v_reuseFailAlloc_2827_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
return v___x_2826_;
}
}
else
{
lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v_a_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2844_; 
lean_del_object(v___x_2814_);
v___x_2828_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries___closed__1);
v___x_2829_ = l_Int_Internal_Linear_Poly_mul(v___y_2823_, v___x_2828_);
v___x_2830_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2829_, v___y_2822_);
v_a_2831_ = lean_ctor_get(v___x_2830_, 0);
v_isSharedCheck_2844_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2844_ == 0)
{
v___x_2833_ = v___x_2830_;
v_isShared_2834_ = v_isSharedCheck_2844_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_a_2831_);
lean_dec(v___x_2830_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2844_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
uint8_t v___x_2835_; 
v___x_2835_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_a_2831_, v___y_2824_);
if (v___x_2835_ == 0)
{
lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2839_; 
v___x_2836_ = lean_box(0);
v___x_2837_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_a_2831_, v___x_2836_, v___y_2824_);
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 0, v___x_2837_);
v___x_2839_ = v___x_2833_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v___x_2837_);
v___x_2839_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
return v___x_2839_;
}
}
else
{
lean_object* v___x_2842_; 
lean_dec(v_a_2831_);
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 0, v___y_2824_);
v___x_2842_ = v___x_2833_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2843_; 
v_reuseFailAlloc_2843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2843_, 0, v___y_2824_);
v___x_2842_ = v_reuseFailAlloc_2843_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
return v___x_2842_;
}
}
}
}
}
v___jp_2845_:
{
lean_object* v___x_2859_; 
v___x_2859_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_fst_2846_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_);
if (lean_obj_tag(v___x_2859_) == 0)
{
lean_object* v_a_2860_; lean_object* v___x_2861_; 
v_a_2860_ = lean_ctor_get(v___x_2859_, 0);
lean_inc(v_a_2860_);
lean_dec_ref_known(v___x_2859_, 1);
v___x_2861_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_snd_2847_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_);
if (lean_obj_tag(v___x_2861_) == 0)
{
lean_object* v_a_2862_; lean_object* v___x_2864_; uint8_t v_isShared_2865_; uint8_t v_isSharedCheck_2881_; 
v_a_2862_ = lean_ctor_get(v___x_2861_, 0);
v_isSharedCheck_2881_ = !lean_is_exclusive(v___x_2861_);
if (v_isSharedCheck_2881_ == 0)
{
v___x_2864_ = v___x_2861_;
v_isShared_2865_ = v_isSharedCheck_2881_;
goto v_resetjp_2863_;
}
else
{
lean_inc(v_a_2862_);
lean_dec(v___x_2861_);
v___x_2864_ = lean_box(0);
v_isShared_2865_ = v_isSharedCheck_2881_;
goto v_resetjp_2863_;
}
v_resetjp_2863_:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; 
v___x_2866_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2866_, 0, v_a_2860_);
lean_ctor_set(v___x_2866_, 1, v_a_2862_);
v___x_2867_ = l_Int_Internal_Linear_Expr_norm(v___x_2866_);
lean_dec_ref_known(v___x_2866_, 2);
v___x_2868_ = l_Int_Internal_Linear_Poly_getConst(v___x_2867_);
v___x_2869_ = lean_int_neg(v___x_2868_);
lean_dec(v___x_2868_);
v___x_2870_ = l_Int_Internal_Linear_Poly_addConst(v___x_2867_, v___x_2869_);
lean_dec(v___x_2869_);
if (lean_obj_tag(v___x_2870_) == 0)
{
lean_object* v___x_2871_; lean_object* v___x_2873_; 
lean_dec_ref_known(v___x_2870_, 1);
lean_del_object(v___x_2814_);
v___x_2871_ = lean_box(1);
if (v_isShared_2865_ == 0)
{
lean_ctor_set(v___x_2864_, 0, v___x_2871_);
v___x_2873_ = v___x_2864_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v___x_2871_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
else
{
lean_object* v___x_2875_; lean_object* v_a_2876_; lean_object* v___x_2877_; uint8_t v___x_2878_; 
lean_del_object(v___x_2864_);
lean_inc_ref(v___x_2870_);
v___x_2875_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewDirection___redArg(v___x_2870_, v___y_2848_);
v_a_2876_ = lean_ctor_get(v___x_2875_, 0);
lean_inc(v_a_2876_);
lean_dec_ref(v___x_2875_);
v___x_2877_ = lean_box(1);
v___x_2878_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_a_2876_, v___x_2877_);
if (v___x_2878_ == 0)
{
lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2879_ = lean_box(0);
v___x_2880_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_a_2876_, v___x_2879_, v___x_2877_);
v___y_2822_ = v___y_2848_;
v___y_2823_ = v___x_2870_;
v___y_2824_ = v___x_2880_;
goto v___jp_2821_;
}
else
{
lean_dec(v_a_2876_);
v___y_2822_ = v___y_2848_;
v___y_2823_ = v___x_2870_;
v___y_2824_ = v___x_2877_;
goto v___jp_2821_;
}
}
}
}
else
{
lean_object* v_a_2882_; lean_object* v___x_2884_; uint8_t v_isShared_2885_; uint8_t v_isSharedCheck_2889_; 
lean_dec(v_a_2860_);
lean_del_object(v___x_2814_);
v_a_2882_ = lean_ctor_get(v___x_2861_, 0);
v_isSharedCheck_2889_ = !lean_is_exclusive(v___x_2861_);
if (v_isSharedCheck_2889_ == 0)
{
v___x_2884_ = v___x_2861_;
v_isShared_2885_ = v_isSharedCheck_2889_;
goto v_resetjp_2883_;
}
else
{
lean_inc(v_a_2882_);
lean_dec(v___x_2861_);
v___x_2884_ = lean_box(0);
v_isShared_2885_ = v_isSharedCheck_2889_;
goto v_resetjp_2883_;
}
v_resetjp_2883_:
{
lean_object* v___x_2887_; 
if (v_isShared_2885_ == 0)
{
v___x_2887_ = v___x_2884_;
goto v_reusejp_2886_;
}
else
{
lean_object* v_reuseFailAlloc_2888_; 
v_reuseFailAlloc_2888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2888_, 0, v_a_2882_);
v___x_2887_ = v_reuseFailAlloc_2888_;
goto v_reusejp_2886_;
}
v_reusejp_2886_:
{
return v___x_2887_;
}
}
}
}
else
{
lean_object* v_a_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2897_; 
lean_dec_ref(v_snd_2847_);
lean_del_object(v___x_2814_);
v_a_2890_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2897_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2897_ == 0)
{
v___x_2892_ = v___x_2859_;
v_isShared_2893_ = v_isSharedCheck_2897_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_a_2890_);
lean_dec(v___x_2859_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2897_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
lean_object* v___x_2895_; 
if (v_isShared_2893_ == 0)
{
v___x_2895_ = v___x_2892_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v_a_2890_);
v___x_2895_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
return v___x_2895_;
}
}
}
}
}
else
{
lean_object* v___x_2938_; lean_object* v___x_2940_; 
lean_dec(v_a_2812_);
v___x_2938_ = lean_box(1);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 0, v___x_2938_);
v___x_2940_ = v___x_2814_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v___x_2938_);
v___x_2940_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
return v___x_2940_;
}
}
}
}
else
{
lean_object* v_a_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2950_; 
v_a_2943_ = lean_ctor_get(v___x_2811_, 0);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2811_);
if (v_isSharedCheck_2950_ == 0)
{
v___x_2945_ = v___x_2811_;
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_a_2943_);
lean_dec(v___x_2811_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2948_; 
if (v_isShared_2946_ == 0)
{
v___x_2948_ = v___x_2945_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_a_2943_);
v___x_2948_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
return v___x_2948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom___boxed(lean_object* v_e_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_, lean_object* v_a_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom(v_e_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_, v_a_2960_, v_a_2961_, v_a_2962_);
lean_dec(v_a_2962_);
lean_dec_ref(v_a_2961_);
lean_dec(v_a_2960_);
lean_dec_ref(v_a_2959_);
lean_dec(v_a_2958_);
lean_dec_ref(v_a_2957_);
lean_dec(v_a_2956_);
lean_dec_ref(v_a_2955_);
lean_dec(v_a_2954_);
lean_dec(v_a_2953_);
lean_dec(v_a_2952_);
return v_res_2964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(lean_object* v_e_2965_, lean_object* v_generation_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_){
_start:
{
lean_object* v___x_2979_; 
v___x_2979_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___redArg(v_e_2965_, v___y_2967_, v___y_2968_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0___boxed(lean_object* v_e_2980_, lean_object* v_generation_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_){
_start:
{
lean_object* v_res_2994_; 
v_res_2994_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Norm_0__Lean_Meta_Grind_Arith_Cutsat_toLinearExprAux___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__0(v_e_2980_, v_generation_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_);
lean_dec(v___y_2992_);
lean_dec_ref(v___y_2991_);
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec(v___y_2984_);
lean_dec(v___y_2983_);
lean_dec(v___y_2982_);
lean_dec(v_generation_2981_);
return v_res_2994_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(lean_object* v_00_u03b2_2995_, lean_object* v_k_2996_, lean_object* v_t_2997_){
_start:
{
uint8_t v___x_2998_; 
v___x_2998_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___redArg(v_k_2996_, v_t_2997_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1___boxed(lean_object* v_00_u03b2_2999_, lean_object* v_k_3000_, lean_object* v_t_3001_){
_start:
{
uint8_t v_res_3002_; lean_object* v_r_3003_; 
v_res_3002_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__1(v_00_u03b2_2999_, v_k_3000_, v_t_3001_);
lean_dec(v_t_3001_);
lean_dec(v_k_3000_);
v_r_3003_ = lean_box(v_res_3002_);
return v_r_3003_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2(lean_object* v_00_u03b2_3004_, lean_object* v_k_3005_, lean_object* v_v_3006_, lean_object* v_t_3007_, lean_object* v_hl_3008_){
_start:
{
lean_object* v___x_3009_; 
v___x_3009_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_previewAtom_spec__2___redArg(v_k_3005_, v_v_3006_, v_t_3007_);
return v___x_3009_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(lean_object* v_x_3010_, lean_object* v_y_3011_){
_start:
{
uint8_t v___x_3012_; 
v___x_3012_ = lean_nat_dec_lt(v_x_3010_, v_y_3011_);
if (v___x_3012_ == 0)
{
uint8_t v___x_3013_; 
v___x_3013_ = lean_nat_dec_eq(v_x_3010_, v_y_3011_);
if (v___x_3013_ == 0)
{
uint8_t v___x_3014_; 
v___x_3014_ = 2;
return v___x_3014_;
}
else
{
uint8_t v___x_3015_; 
v___x_3015_ = 1;
return v___x_3015_;
}
}
else
{
uint8_t v___x_3016_; 
v___x_3016_ = 0;
return v___x_3016_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0___boxed(lean_object* v_x_3017_, lean_object* v_y_3018_){
_start:
{
uint8_t v_res_3019_; lean_object* v_r_3020_; 
v_res_3019_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__0(v_x_3017_, v_y_3018_);
lean_dec(v_y_3018_);
lean_dec(v_x_3017_);
v_r_3020_ = lean_box(v_res_3019_);
return v_r_3020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__1(lean_object* v___f_3021_, lean_object* v_x1_3022_, lean_object* v_x2_3023_){
_start:
{
lean_object* v___x_3024_; 
v___x_3024_ = l_Std_DTreeMap_Internal_Impl_union___at___00Std_DTreeMap_union_spec__0___redArg(v___f_3021_, v_x1_3022_, v_x2_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__3(lean_object* v___f_3025_, lean_object* v_x1_3026_, lean_object* v_x2_3027_){
_start:
{
lean_object* v___x_3028_; 
v___x_3028_ = l_Std_DTreeMap_Internal_Impl_inter___at___00Std_DTreeMap_inter_spec__0___redArg(v___f_3025_, v_x1_3026_, v_x2_3027_);
return v___x_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2(lean_object* v_supported_3031_, lean_object* v_sub_3032_){
_start:
{
lean_object* v___x_3033_; uint8_t v___x_3034_; 
v___x_3033_ = lean_apply_1(v_supported_3031_, v_sub_3032_);
v___x_3034_ = lean_unbox(v___x_3033_);
if (v___x_3034_ == 0)
{
lean_object* v___x_3035_; 
v___x_3035_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2___closed__0));
return v___x_3035_;
}
else
{
lean_object* v___x_3036_; 
v___x_3036_ = lean_box(0);
return v___x_3036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(lean_object* v_x_3037_){
_start:
{
lean_object* v___x_3038_; 
v___x_3038_ = lean_box(0);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0___boxed(lean_object* v_x_3039_){
_start:
{
lean_object* v_res_3040_; 
v_res_3040_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__0(v_x_3039_);
lean_dec_ref(v_x_3039_);
return v_res_3040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(lean_object* v_a_3041_, lean_object* v_x_3042_){
_start:
{
if (lean_obj_tag(v_x_3042_) == 0)
{
lean_object* v___x_3043_; 
v___x_3043_ = lean_box(0);
return v___x_3043_;
}
else
{
lean_object* v_key_3044_; lean_object* v_value_3045_; lean_object* v_tail_3046_; uint8_t v___x_3047_; 
v_key_3044_ = lean_ctor_get(v_x_3042_, 0);
v_value_3045_ = lean_ctor_get(v_x_3042_, 1);
v_tail_3046_ = lean_ctor_get(v_x_3042_, 2);
v___x_3047_ = l_Lean_ExprStructEq_beq(v_key_3044_, v_a_3041_);
if (v___x_3047_ == 0)
{
v_x_3042_ = v_tail_3046_;
goto _start;
}
else
{
lean_object* v___x_3049_; 
lean_inc(v_value_3045_);
v___x_3049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3049_, 0, v_value_3045_);
return v___x_3049_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_a_3050_, lean_object* v_x_3051_){
_start:
{
lean_object* v_res_3052_; 
v_res_3052_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3050_, v_x_3051_);
lean_dec(v_x_3051_);
lean_dec_ref(v_a_3050_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(lean_object* v_m_3053_, lean_object* v_a_3054_){
_start:
{
lean_object* v_buckets_3055_; lean_object* v___x_3056_; uint64_t v___x_3057_; uint64_t v___x_3058_; uint64_t v___x_3059_; uint64_t v_fold_3060_; uint64_t v___x_3061_; uint64_t v___x_3062_; uint64_t v___x_3063_; size_t v___x_3064_; size_t v___x_3065_; size_t v___x_3066_; size_t v___x_3067_; size_t v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; 
v_buckets_3055_ = lean_ctor_get(v_m_3053_, 1);
v___x_3056_ = lean_array_get_size(v_buckets_3055_);
v___x_3057_ = l_Lean_ExprStructEq_hash(v_a_3054_);
v___x_3058_ = 32ULL;
v___x_3059_ = lean_uint64_shift_right(v___x_3057_, v___x_3058_);
v_fold_3060_ = lean_uint64_xor(v___x_3057_, v___x_3059_);
v___x_3061_ = 16ULL;
v___x_3062_ = lean_uint64_shift_right(v_fold_3060_, v___x_3061_);
v___x_3063_ = lean_uint64_xor(v_fold_3060_, v___x_3062_);
v___x_3064_ = lean_uint64_to_usize(v___x_3063_);
v___x_3065_ = lean_usize_of_nat(v___x_3056_);
v___x_3066_ = ((size_t)1ULL);
v___x_3067_ = lean_usize_sub(v___x_3065_, v___x_3066_);
v___x_3068_ = lean_usize_land(v___x_3064_, v___x_3067_);
v___x_3069_ = lean_array_uget_borrowed(v_buckets_3055_, v___x_3068_);
v___x_3070_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3054_, v___x_3069_);
return v___x_3070_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_m_3071_, lean_object* v_a_3072_){
_start:
{
lean_object* v_res_3073_; 
v_res_3073_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3071_, v_a_3072_);
lean_dec_ref(v_a_3072_);
lean_dec_ref(v_m_3071_);
return v_res_3073_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_3074_, lean_object* v_x_3075_){
_start:
{
if (lean_obj_tag(v_x_3075_) == 0)
{
uint8_t v___x_3076_; 
v___x_3076_ = 0;
return v___x_3076_;
}
else
{
lean_object* v_key_3077_; lean_object* v_tail_3078_; uint8_t v___x_3079_; 
v_key_3077_ = lean_ctor_get(v_x_3075_, 0);
v_tail_3078_ = lean_ctor_get(v_x_3075_, 2);
v___x_3079_ = l_Lean_ExprStructEq_beq(v_key_3077_, v_a_3074_);
if (v___x_3079_ == 0)
{
v_x_3075_ = v_tail_3078_;
goto _start;
}
else
{
return v___x_3079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_3081_, lean_object* v_x_3082_){
_start:
{
uint8_t v_res_3083_; lean_object* v_r_3084_; 
v_res_3083_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3081_, v_x_3082_);
lean_dec(v_x_3082_);
lean_dec_ref(v_a_3081_);
v_r_3084_ = lean_box(v_res_3083_);
return v_r_3084_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_3085_, lean_object* v_x_3086_){
_start:
{
if (lean_obj_tag(v_x_3086_) == 0)
{
return v_x_3085_;
}
else
{
lean_object* v_key_3087_; lean_object* v_value_3088_; lean_object* v_tail_3089_; lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3112_; 
v_key_3087_ = lean_ctor_get(v_x_3086_, 0);
v_value_3088_ = lean_ctor_get(v_x_3086_, 1);
v_tail_3089_ = lean_ctor_get(v_x_3086_, 2);
v_isSharedCheck_3112_ = !lean_is_exclusive(v_x_3086_);
if (v_isSharedCheck_3112_ == 0)
{
v___x_3091_ = v_x_3086_;
v_isShared_3092_ = v_isSharedCheck_3112_;
goto v_resetjp_3090_;
}
else
{
lean_inc(v_tail_3089_);
lean_inc(v_value_3088_);
lean_inc(v_key_3087_);
lean_dec(v_x_3086_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3112_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3093_; uint64_t v___x_3094_; uint64_t v___x_3095_; uint64_t v___x_3096_; uint64_t v_fold_3097_; uint64_t v___x_3098_; uint64_t v___x_3099_; uint64_t v___x_3100_; size_t v___x_3101_; size_t v___x_3102_; size_t v___x_3103_; size_t v___x_3104_; size_t v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3108_; 
v___x_3093_ = lean_array_get_size(v_x_3085_);
v___x_3094_ = l_Lean_ExprStructEq_hash(v_key_3087_);
v___x_3095_ = 32ULL;
v___x_3096_ = lean_uint64_shift_right(v___x_3094_, v___x_3095_);
v_fold_3097_ = lean_uint64_xor(v___x_3094_, v___x_3096_);
v___x_3098_ = 16ULL;
v___x_3099_ = lean_uint64_shift_right(v_fold_3097_, v___x_3098_);
v___x_3100_ = lean_uint64_xor(v_fold_3097_, v___x_3099_);
v___x_3101_ = lean_uint64_to_usize(v___x_3100_);
v___x_3102_ = lean_usize_of_nat(v___x_3093_);
v___x_3103_ = ((size_t)1ULL);
v___x_3104_ = lean_usize_sub(v___x_3102_, v___x_3103_);
v___x_3105_ = lean_usize_land(v___x_3101_, v___x_3104_);
v___x_3106_ = lean_array_uget_borrowed(v_x_3085_, v___x_3105_);
lean_inc(v___x_3106_);
if (v_isShared_3092_ == 0)
{
lean_ctor_set(v___x_3091_, 2, v___x_3106_);
v___x_3108_ = v___x_3091_;
goto v_reusejp_3107_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v_key_3087_);
lean_ctor_set(v_reuseFailAlloc_3111_, 1, v_value_3088_);
lean_ctor_set(v_reuseFailAlloc_3111_, 2, v___x_3106_);
v___x_3108_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3107_;
}
v_reusejp_3107_:
{
lean_object* v___x_3109_; 
v___x_3109_ = lean_array_uset(v_x_3085_, v___x_3105_, v___x_3108_);
v_x_3085_ = v___x_3109_;
v_x_3086_ = v_tail_3089_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object* v_i_3113_, lean_object* v_source_3114_, lean_object* v_target_3115_){
_start:
{
lean_object* v___x_3116_; uint8_t v___x_3117_; 
v___x_3116_ = lean_array_get_size(v_source_3114_);
v___x_3117_ = lean_nat_dec_lt(v_i_3113_, v___x_3116_);
if (v___x_3117_ == 0)
{
lean_dec_ref(v_source_3114_);
lean_dec(v_i_3113_);
return v_target_3115_;
}
else
{
lean_object* v_es_3118_; lean_object* v___x_3119_; lean_object* v_source_3120_; lean_object* v_target_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v_es_3118_ = lean_array_fget(v_source_3114_, v_i_3113_);
v___x_3119_ = lean_box(0);
v_source_3120_ = lean_array_fset(v_source_3114_, v_i_3113_, v___x_3119_);
v_target_3121_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_target_3115_, v_es_3118_);
v___x_3122_ = lean_unsigned_to_nat(1u);
v___x_3123_ = lean_nat_add(v_i_3113_, v___x_3122_);
lean_dec(v_i_3113_);
v_i_3113_ = v___x_3123_;
v_source_3114_ = v_source_3120_;
v_target_3115_ = v_target_3121_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_data_3125_){
_start:
{
lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v_nbuckets_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; 
v___x_3126_ = lean_array_get_size(v_data_3125_);
v___x_3127_ = lean_unsigned_to_nat(2u);
v_nbuckets_3128_ = lean_nat_mul(v___x_3126_, v___x_3127_);
v___x_3129_ = lean_unsigned_to_nat(0u);
v___x_3130_ = lean_box(0);
v___x_3131_ = lean_mk_array(v_nbuckets_3128_, v___x_3130_);
v___x_3132_ = lean_array_propagate_mark(v_data_3125_, v___x_3131_);
v___x_3133_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v___x_3129_, v_data_3125_, v___x_3132_);
return v___x_3133_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_a_3134_, lean_object* v_b_3135_, lean_object* v_x_3136_){
_start:
{
if (lean_obj_tag(v_x_3136_) == 0)
{
lean_dec(v_b_3135_);
lean_dec_ref(v_a_3134_);
return v_x_3136_;
}
else
{
lean_object* v_key_3137_; lean_object* v_value_3138_; lean_object* v_tail_3139_; lean_object* v___x_3141_; uint8_t v_isShared_3142_; uint8_t v_isSharedCheck_3151_; 
v_key_3137_ = lean_ctor_get(v_x_3136_, 0);
v_value_3138_ = lean_ctor_get(v_x_3136_, 1);
v_tail_3139_ = lean_ctor_get(v_x_3136_, 2);
v_isSharedCheck_3151_ = !lean_is_exclusive(v_x_3136_);
if (v_isSharedCheck_3151_ == 0)
{
v___x_3141_ = v_x_3136_;
v_isShared_3142_ = v_isSharedCheck_3151_;
goto v_resetjp_3140_;
}
else
{
lean_inc(v_tail_3139_);
lean_inc(v_value_3138_);
lean_inc(v_key_3137_);
lean_dec(v_x_3136_);
v___x_3141_ = lean_box(0);
v_isShared_3142_ = v_isSharedCheck_3151_;
goto v_resetjp_3140_;
}
v_resetjp_3140_:
{
uint8_t v___x_3143_; 
v___x_3143_ = l_Lean_ExprStructEq_beq(v_key_3137_, v_a_3134_);
if (v___x_3143_ == 0)
{
lean_object* v___x_3144_; lean_object* v___x_3146_; 
v___x_3144_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3134_, v_b_3135_, v_tail_3139_);
if (v_isShared_3142_ == 0)
{
lean_ctor_set(v___x_3141_, 2, v___x_3144_);
v___x_3146_ = v___x_3141_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3147_; 
v_reuseFailAlloc_3147_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3147_, 0, v_key_3137_);
lean_ctor_set(v_reuseFailAlloc_3147_, 1, v_value_3138_);
lean_ctor_set(v_reuseFailAlloc_3147_, 2, v___x_3144_);
v___x_3146_ = v_reuseFailAlloc_3147_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
return v___x_3146_;
}
}
else
{
lean_object* v___x_3149_; 
lean_dec(v_value_3138_);
lean_dec(v_key_3137_);
if (v_isShared_3142_ == 0)
{
lean_ctor_set(v___x_3141_, 1, v_b_3135_);
lean_ctor_set(v___x_3141_, 0, v_a_3134_);
v___x_3149_ = v___x_3141_;
goto v_reusejp_3148_;
}
else
{
lean_object* v_reuseFailAlloc_3150_; 
v_reuseFailAlloc_3150_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3150_, 0, v_a_3134_);
lean_ctor_set(v_reuseFailAlloc_3150_, 1, v_b_3135_);
lean_ctor_set(v_reuseFailAlloc_3150_, 2, v_tail_3139_);
v___x_3149_ = v_reuseFailAlloc_3150_;
goto v_reusejp_3148_;
}
v_reusejp_3148_:
{
return v___x_3149_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(lean_object* v_m_3152_, lean_object* v_a_3153_, lean_object* v_b_3154_){
_start:
{
lean_object* v_size_3155_; lean_object* v_buckets_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3199_; 
v_size_3155_ = lean_ctor_get(v_m_3152_, 0);
v_buckets_3156_ = lean_ctor_get(v_m_3152_, 1);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_m_3152_);
if (v_isSharedCheck_3199_ == 0)
{
v___x_3158_ = v_m_3152_;
v_isShared_3159_ = v_isSharedCheck_3199_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_buckets_3156_);
lean_inc(v_size_3155_);
lean_dec(v_m_3152_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3199_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3160_; uint64_t v___x_3161_; uint64_t v___x_3162_; uint64_t v___x_3163_; uint64_t v_fold_3164_; uint64_t v___x_3165_; uint64_t v___x_3166_; uint64_t v___x_3167_; size_t v___x_3168_; size_t v___x_3169_; size_t v___x_3170_; size_t v___x_3171_; size_t v___x_3172_; lean_object* v_bkt_3173_; uint8_t v___x_3174_; 
v___x_3160_ = lean_array_get_size(v_buckets_3156_);
v___x_3161_ = l_Lean_ExprStructEq_hash(v_a_3153_);
v___x_3162_ = 32ULL;
v___x_3163_ = lean_uint64_shift_right(v___x_3161_, v___x_3162_);
v_fold_3164_ = lean_uint64_xor(v___x_3161_, v___x_3163_);
v___x_3165_ = 16ULL;
v___x_3166_ = lean_uint64_shift_right(v_fold_3164_, v___x_3165_);
v___x_3167_ = lean_uint64_xor(v_fold_3164_, v___x_3166_);
v___x_3168_ = lean_uint64_to_usize(v___x_3167_);
v___x_3169_ = lean_usize_of_nat(v___x_3160_);
v___x_3170_ = ((size_t)1ULL);
v___x_3171_ = lean_usize_sub(v___x_3169_, v___x_3170_);
v___x_3172_ = lean_usize_land(v___x_3168_, v___x_3171_);
v_bkt_3173_ = lean_array_uget_borrowed(v_buckets_3156_, v___x_3172_);
v___x_3174_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3153_, v_bkt_3173_);
if (v___x_3174_ == 0)
{
lean_object* v___x_3175_; lean_object* v_size_x27_3176_; lean_object* v___x_3177_; lean_object* v_buckets_x27_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; uint8_t v___x_3184_; 
v___x_3175_ = lean_unsigned_to_nat(1u);
v_size_x27_3176_ = lean_nat_add(v_size_3155_, v___x_3175_);
lean_dec(v_size_3155_);
lean_inc(v_bkt_3173_);
v___x_3177_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3177_, 0, v_a_3153_);
lean_ctor_set(v___x_3177_, 1, v_b_3154_);
lean_ctor_set(v___x_3177_, 2, v_bkt_3173_);
v_buckets_x27_3178_ = lean_array_uset(v_buckets_3156_, v___x_3172_, v___x_3177_);
v___x_3179_ = lean_unsigned_to_nat(4u);
v___x_3180_ = lean_nat_mul(v_size_x27_3176_, v___x_3179_);
v___x_3181_ = lean_unsigned_to_nat(3u);
v___x_3182_ = lean_nat_div(v___x_3180_, v___x_3181_);
lean_dec(v___x_3180_);
v___x_3183_ = lean_array_get_size(v_buckets_x27_3178_);
v___x_3184_ = lean_nat_dec_le(v___x_3182_, v___x_3183_);
lean_dec(v___x_3182_);
if (v___x_3184_ == 0)
{
lean_object* v_val_3185_; lean_object* v___x_3187_; 
v_val_3185_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_buckets_x27_3178_);
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 1, v_val_3185_);
lean_ctor_set(v___x_3158_, 0, v_size_x27_3176_);
v___x_3187_ = v___x_3158_;
goto v_reusejp_3186_;
}
else
{
lean_object* v_reuseFailAlloc_3188_; 
v_reuseFailAlloc_3188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3188_, 0, v_size_x27_3176_);
lean_ctor_set(v_reuseFailAlloc_3188_, 1, v_val_3185_);
v___x_3187_ = v_reuseFailAlloc_3188_;
goto v_reusejp_3186_;
}
v_reusejp_3186_:
{
return v___x_3187_;
}
}
else
{
lean_object* v___x_3190_; 
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 1, v_buckets_x27_3178_);
lean_ctor_set(v___x_3158_, 0, v_size_x27_3176_);
v___x_3190_ = v___x_3158_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v_size_x27_3176_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v_buckets_x27_3178_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
return v___x_3190_;
}
}
}
else
{
lean_object* v___x_3192_; lean_object* v_buckets_x27_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3197_; 
lean_inc(v_bkt_3173_);
v___x_3192_ = lean_box(0);
v_buckets_x27_3193_ = lean_array_uset(v_buckets_3156_, v___x_3172_, v___x_3192_);
v___x_3194_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3153_, v_b_3154_, v_bkt_3173_);
v___x_3195_ = lean_array_uset(v_buckets_x27_3193_, v___x_3172_, v___x_3194_);
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 1, v___x_3195_);
v___x_3197_ = v___x_3158_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v_size_3155_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v___x_3195_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(lean_object* v_atom_3206_, lean_object* v_and_3207_, lean_object* v_or_3208_, lean_object* v_skip_x3f_3209_, lean_object* v_skipConjunct_x3f_3210_, lean_object* v_finishOr_x3f_3211_, lean_object* v_e_3212_, lean_object* v_a_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_){
_start:
{
lean_object* v_a_3227_; lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = lean_st_ref_get(v_a_3213_);
v___x_3233_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3232_, v_e_3212_);
lean_dec(v___x_3232_);
if (lean_obj_tag(v___x_3233_) == 0)
{
lean_object* v___x_3234_; 
lean_inc_ref(v_skip_x3f_3209_);
lean_inc_ref(v_e_3212_);
v___x_3234_ = lean_apply_1(v_skip_x3f_3209_, v_e_3212_);
if (lean_obj_tag(v___x_3234_) == 1)
{
lean_object* v_val_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3245_; 
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_dec_ref(v_atom_3206_);
v_val_3235_ = lean_ctor_get(v___x_3234_, 0);
v_isSharedCheck_3245_ = !lean_is_exclusive(v___x_3234_);
if (v_isSharedCheck_3245_ == 0)
{
v___x_3237_ = v___x_3234_;
v_isShared_3238_ = v_isSharedCheck_3245_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_val_3235_);
lean_dec(v___x_3234_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3245_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3243_; 
v___x_3239_ = lean_st_ref_take(v_a_3213_);
lean_inc(v_val_3235_);
v___x_3240_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3239_, v_e_3212_, v_val_3235_);
v___x_3241_ = lean_st_ref_put(v_a_3213_, v___x_3240_);
if (v_isShared_3238_ == 0)
{
lean_ctor_set_tag(v___x_3237_, 0);
v___x_3243_ = v___x_3237_;
goto v_reusejp_3242_;
}
else
{
lean_object* v_reuseFailAlloc_3244_; 
v_reuseFailAlloc_3244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3244_, 0, v_val_3235_);
v___x_3243_ = v_reuseFailAlloc_3244_;
goto v_reusejp_3242_;
}
v_reusejp_3242_:
{
return v___x_3243_;
}
}
}
else
{
lean_object* v___x_3246_; uint8_t v___x_3247_; 
lean_dec(v___x_3234_);
v___x_3246_ = l_Lean_Expr_cleanupAnnotations(v_e_3212_);
v___x_3247_ = l_Lean_Expr_isApp(v___x_3246_);
if (v___x_3247_ == 0)
{
lean_object* v___x_3248_; 
lean_dec_ref(v___x_3246_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_inc(v___y_3224_);
lean_inc_ref(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v___y_3221_);
lean_inc(v___y_3220_);
lean_inc_ref(v___y_3219_);
lean_inc(v___y_3218_);
lean_inc_ref(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc(v___y_3215_);
lean_inc(v___y_3214_);
lean_inc_ref(v_e_3212_);
v___x_3248_ = lean_apply_13(v_atom_3206_, v_e_3212_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, lean_box(0));
if (lean_obj_tag(v___x_3248_) == 0)
{
lean_object* v_a_3249_; 
v_a_3249_ = lean_ctor_get(v___x_3248_, 0);
lean_inc(v_a_3249_);
lean_dec_ref_known(v___x_3248_, 1);
v_a_3227_ = v_a_3249_;
goto v___jp_3226_;
}
else
{
lean_dec_ref(v_e_3212_);
return v___x_3248_;
}
}
else
{
lean_object* v___x_3250_; uint8_t v___x_3251_; 
v___x_3250_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3246_);
v___x_3251_ = l_Lean_Expr_isApp(v___x_3250_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; 
lean_dec_ref(v___x_3250_);
lean_dec_ref(v___x_3246_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_inc(v___y_3224_);
lean_inc_ref(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v___y_3221_);
lean_inc(v___y_3220_);
lean_inc_ref(v___y_3219_);
lean_inc(v___y_3218_);
lean_inc_ref(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc(v___y_3215_);
lean_inc(v___y_3214_);
lean_inc_ref(v_e_3212_);
v___x_3252_ = lean_apply_13(v_atom_3206_, v_e_3212_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, lean_box(0));
if (lean_obj_tag(v___x_3252_) == 0)
{
lean_object* v_a_3253_; 
v_a_3253_ = lean_ctor_get(v___x_3252_, 0);
lean_inc(v_a_3253_);
lean_dec_ref_known(v___x_3252_, 1);
v_a_3227_ = v_a_3253_;
goto v___jp_3226_;
}
else
{
lean_dec_ref(v_e_3212_);
return v___x_3252_;
}
}
else
{
lean_object* v_arg_3254_; lean_object* v_arg_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; uint8_t v___x_3258_; 
v_arg_3254_ = lean_ctor_get(v___x_3246_, 1);
lean_inc_ref(v_arg_3254_);
lean_dec_ref(v___x_3246_);
v_arg_3255_ = lean_ctor_get(v___x_3250_, 1);
lean_inc_ref(v_arg_3255_);
v___x_3256_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3250_);
lean_dec_ref(v___x_3250_);
v___x_3257_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3258_ = l_Lean_Expr_isConstOf(v___x_3256_, v___x_3257_);
if (v___x_3258_ == 0)
{
lean_object* v___x_3259_; uint8_t v___x_3260_; 
v___x_3259_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3260_ = l_Lean_Expr_isConstOf(v___x_3256_, v___x_3259_);
lean_dec_ref(v___x_3256_);
if (v___x_3260_ == 0)
{
lean_object* v___x_3261_; 
lean_dec_ref(v_arg_3255_);
lean_dec_ref(v_arg_3254_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_inc(v___y_3224_);
lean_inc_ref(v___y_3223_);
lean_inc(v___y_3222_);
lean_inc_ref(v___y_3221_);
lean_inc(v___y_3220_);
lean_inc_ref(v___y_3219_);
lean_inc(v___y_3218_);
lean_inc_ref(v___y_3217_);
lean_inc(v___y_3216_);
lean_inc(v___y_3215_);
lean_inc(v___y_3214_);
lean_inc_ref(v_e_3212_);
v___x_3261_ = lean_apply_13(v_atom_3206_, v_e_3212_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, lean_box(0));
if (lean_obj_tag(v___x_3261_) == 0)
{
lean_object* v_a_3262_; 
v_a_3262_ = lean_ctor_get(v___x_3261_, 0);
lean_inc(v_a_3262_);
lean_dec_ref_known(v___x_3261_, 1);
v_a_3227_ = v_a_3262_;
goto v___jp_3226_;
}
else
{
lean_dec_ref(v_e_3212_);
return v___x_3261_;
}
}
else
{
lean_object* v___x_3263_; 
lean_inc_ref(v_finishOr_x3f_3211_);
lean_inc_ref(v_skip_x3f_3209_);
lean_inc(v_or_3208_);
lean_inc(v_and_3207_);
lean_inc_ref(v_atom_3206_);
lean_inc_ref(v_skipConjunct_x3f_3210_);
v___x_3263_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3210_, v_atom_3206_, v_and_3207_, v_or_3208_, v_skip_x3f_3209_, v_finishOr_x3f_3211_, v_arg_3255_, v_a_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_);
if (lean_obj_tag(v___x_3263_) == 0)
{
lean_object* v_a_3264_; lean_object* v___x_3265_; 
v_a_3264_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_a_3264_);
lean_dec_ref_known(v___x_3263_, 1);
lean_inc(v_and_3207_);
v___x_3265_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3210_, v_atom_3206_, v_and_3207_, v_or_3208_, v_skip_x3f_3209_, v_finishOr_x3f_3211_, v_arg_3254_, v_a_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_);
if (lean_obj_tag(v___x_3265_) == 0)
{
lean_object* v_a_3266_; lean_object* v___x_3267_; 
v_a_3266_ = lean_ctor_get(v___x_3265_, 0);
lean_inc(v_a_3266_);
lean_dec_ref_known(v___x_3265_, 1);
v___x_3267_ = lean_apply_2(v_and_3207_, v_a_3264_, v_a_3266_);
v_a_3227_ = v___x_3267_;
goto v___jp_3226_;
}
else
{
lean_dec(v_a_3264_);
lean_dec_ref(v_e_3212_);
lean_dec(v_and_3207_);
return v___x_3265_;
}
}
else
{
lean_dec_ref(v_arg_3254_);
lean_dec_ref(v_e_3212_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_dec_ref(v_atom_3206_);
return v___x_3263_;
}
}
}
else
{
lean_object* v___x_3268_; 
lean_dec_ref(v___x_3256_);
lean_inc_ref(v_finishOr_x3f_3211_);
lean_inc_ref(v_skipConjunct_x3f_3210_);
lean_inc_ref(v_skip_x3f_3209_);
lean_inc(v_or_3208_);
lean_inc(v_and_3207_);
lean_inc_ref(v_atom_3206_);
v___x_3268_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3206_, v_and_3207_, v_or_3208_, v_skip_x3f_3209_, v_skipConjunct_x3f_3210_, v_finishOr_x3f_3211_, v_arg_3255_, v_a_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_);
if (lean_obj_tag(v___x_3268_) == 0)
{
lean_object* v_a_3269_; lean_object* v___x_3270_; 
v_a_3269_ = lean_ctor_get(v___x_3268_, 0);
lean_inc_n(v_a_3269_, 2);
lean_dec_ref_known(v___x_3268_, 1);
lean_inc_ref(v_finishOr_x3f_3211_);
v___x_3270_ = lean_apply_1(v_finishOr_x3f_3211_, v_a_3269_);
if (lean_obj_tag(v___x_3270_) == 1)
{
lean_object* v_val_3271_; 
lean_dec(v_a_3269_);
lean_dec_ref(v_arg_3254_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_dec_ref(v_atom_3206_);
v_val_3271_ = lean_ctor_get(v___x_3270_, 0);
lean_inc(v_val_3271_);
lean_dec_ref_known(v___x_3270_, 1);
v_a_3227_ = v_val_3271_;
goto v___jp_3226_;
}
else
{
lean_object* v___x_3272_; 
lean_dec(v___x_3270_);
lean_inc(v_or_3208_);
v___x_3272_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3206_, v_and_3207_, v_or_3208_, v_skip_x3f_3209_, v_skipConjunct_x3f_3210_, v_finishOr_x3f_3211_, v_arg_3254_, v_a_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_);
if (lean_obj_tag(v___x_3272_) == 0)
{
lean_object* v_a_3273_; lean_object* v___x_3274_; 
v_a_3273_ = lean_ctor_get(v___x_3272_, 0);
lean_inc(v_a_3273_);
lean_dec_ref_known(v___x_3272_, 1);
v___x_3274_ = lean_apply_2(v_or_3208_, v_a_3269_, v_a_3273_);
v_a_3227_ = v___x_3274_;
goto v___jp_3226_;
}
else
{
lean_dec(v_a_3269_);
lean_dec_ref(v_e_3212_);
lean_dec(v_or_3208_);
return v___x_3272_;
}
}
}
else
{
lean_dec_ref(v_arg_3254_);
lean_dec_ref(v_e_3212_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_dec_ref(v_atom_3206_);
return v___x_3268_;
}
}
}
}
}
}
else
{
lean_object* v_val_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3282_; 
lean_dec_ref(v_e_3212_);
lean_dec_ref(v_finishOr_x3f_3211_);
lean_dec_ref(v_skipConjunct_x3f_3210_);
lean_dec_ref(v_skip_x3f_3209_);
lean_dec(v_or_3208_);
lean_dec(v_and_3207_);
lean_dec_ref(v_atom_3206_);
v_val_3275_ = lean_ctor_get(v___x_3233_, 0);
v_isSharedCheck_3282_ = !lean_is_exclusive(v___x_3233_);
if (v_isSharedCheck_3282_ == 0)
{
v___x_3277_ = v___x_3233_;
v_isShared_3278_ = v_isSharedCheck_3282_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_val_3275_);
lean_dec(v___x_3233_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3282_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v___x_3280_; 
if (v_isShared_3278_ == 0)
{
lean_ctor_set_tag(v___x_3277_, 0);
v___x_3280_ = v___x_3277_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v_val_3275_);
v___x_3280_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
return v___x_3280_;
}
}
}
v___jp_3226_:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; 
v___x_3228_ = lean_st_ref_take(v_a_3213_);
lean_inc(v_a_3227_);
v___x_3229_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3228_, v_e_3212_, v_a_3227_);
v___x_3230_ = lean_st_ref_put(v_a_3213_, v___x_3229_);
v___x_3231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3231_, 0, v_a_3227_);
return v___x_3231_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(lean_object* v_skipConjunct_x3f_3283_, lean_object* v_atom_3284_, lean_object* v_and_3285_, lean_object* v_or_3286_, lean_object* v_skip_x3f_3287_, lean_object* v_finishOr_x3f_3288_, lean_object* v_e_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v___x_3303_; 
lean_inc_ref(v_skipConjunct_x3f_3283_);
lean_inc_ref(v_e_3289_);
v___x_3303_ = lean_apply_1(v_skipConjunct_x3f_3283_, v_e_3289_);
if (lean_obj_tag(v___x_3303_) == 1)
{
lean_object* v_val_3304_; lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3311_; 
lean_dec_ref(v_e_3289_);
lean_dec_ref(v_finishOr_x3f_3288_);
lean_dec_ref(v_skip_x3f_3287_);
lean_dec(v_or_3286_);
lean_dec(v_and_3285_);
lean_dec_ref(v_atom_3284_);
lean_dec_ref(v_skipConjunct_x3f_3283_);
v_val_3304_ = lean_ctor_get(v___x_3303_, 0);
v_isSharedCheck_3311_ = !lean_is_exclusive(v___x_3303_);
if (v_isSharedCheck_3311_ == 0)
{
v___x_3306_ = v___x_3303_;
v_isShared_3307_ = v_isSharedCheck_3311_;
goto v_resetjp_3305_;
}
else
{
lean_inc(v_val_3304_);
lean_dec(v___x_3303_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3311_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
lean_object* v___x_3309_; 
if (v_isShared_3307_ == 0)
{
lean_ctor_set_tag(v___x_3306_, 0);
v___x_3309_ = v___x_3306_;
goto v_reusejp_3308_;
}
else
{
lean_object* v_reuseFailAlloc_3310_; 
v_reuseFailAlloc_3310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3310_, 0, v_val_3304_);
v___x_3309_ = v_reuseFailAlloc_3310_;
goto v_reusejp_3308_;
}
v_reusejp_3308_:
{
return v___x_3309_;
}
}
}
else
{
lean_object* v___x_3312_; 
lean_dec(v___x_3303_);
v___x_3312_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3284_, v_and_3285_, v_or_3286_, v_skip_x3f_3287_, v_skipConjunct_x3f_3283_, v_finishOr_x3f_3288_, v_e_3289_, v___y_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_);
return v___x_3312_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_3313_ = _args[0];
lean_object* v_atom_3314_ = _args[1];
lean_object* v_and_3315_ = _args[2];
lean_object* v_or_3316_ = _args[3];
lean_object* v_skip_x3f_3317_ = _args[4];
lean_object* v_finishOr_x3f_3318_ = _args[5];
lean_object* v_e_3319_ = _args[6];
lean_object* v___y_3320_ = _args[7];
lean_object* v___y_3321_ = _args[8];
lean_object* v___y_3322_ = _args[9];
lean_object* v___y_3323_ = _args[10];
lean_object* v___y_3324_ = _args[11];
lean_object* v___y_3325_ = _args[12];
lean_object* v___y_3326_ = _args[13];
lean_object* v___y_3327_ = _args[14];
lean_object* v___y_3328_ = _args[15];
lean_object* v___y_3329_ = _args[16];
lean_object* v___y_3330_ = _args[17];
lean_object* v___y_3331_ = _args[18];
lean_object* v___y_3332_ = _args[19];
_start:
{
lean_object* v_res_3333_; 
v_res_3333_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___lam__0(v_skipConjunct_x3f_3313_, v_atom_3314_, v_and_3315_, v_or_3316_, v_skip_x3f_3317_, v_finishOr_x3f_3318_, v_e_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3324_);
lean_dec(v___y_3323_);
lean_dec(v___y_3322_);
lean_dec(v___y_3321_);
lean_dec(v___y_3320_);
return v_res_3333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3334_ = _args[0];
lean_object* v_and_3335_ = _args[1];
lean_object* v_or_3336_ = _args[2];
lean_object* v_skip_x3f_3337_ = _args[3];
lean_object* v_skipConjunct_x3f_3338_ = _args[4];
lean_object* v_finishOr_x3f_3339_ = _args[5];
lean_object* v_e_3340_ = _args[6];
lean_object* v_a_3341_ = _args[7];
lean_object* v___y_3342_ = _args[8];
lean_object* v___y_3343_ = _args[9];
lean_object* v___y_3344_ = _args[10];
lean_object* v___y_3345_ = _args[11];
lean_object* v___y_3346_ = _args[12];
lean_object* v___y_3347_ = _args[13];
lean_object* v___y_3348_ = _args[14];
lean_object* v___y_3349_ = _args[15];
lean_object* v___y_3350_ = _args[16];
lean_object* v___y_3351_ = _args[17];
lean_object* v___y_3352_ = _args[18];
lean_object* v___y_3353_ = _args[19];
_start:
{
lean_object* v_res_3354_; 
v_res_3354_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3334_, v_and_3335_, v_or_3336_, v_skip_x3f_3337_, v_skipConjunct_x3f_3338_, v_finishOr_x3f_3339_, v_e_3340_, v_a_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3347_);
lean_dec(v___y_3346_);
lean_dec_ref(v___y_3345_);
lean_dec(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec(v___y_3342_);
lean_dec(v_a_3341_);
return v_res_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(lean_object* v_x_3355_){
_start:
{
lean_object* v___x_3356_; 
v___x_3356_ = lean_box(0);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1___boxed(lean_object* v_x_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___lam__1(v_x_3357_);
lean_dec(v_x_3357_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(lean_object* v_atom_3361_, lean_object* v_and_3362_, lean_object* v_or_3363_, lean_object* v_e_3364_, lean_object* v_known_x3f_3365_, lean_object* v_a_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_){
_start:
{
lean_object* v___f_3379_; lean_object* v___f_3380_; lean_object* v___x_3381_; 
v___f_3379_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__0));
v___f_3380_ = ((lean_object*)(l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___closed__1));
v___x_3381_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3361_, v_and_3362_, v_or_3363_, v_known_x3f_3365_, v___f_3379_, v___f_3380_, v_e_3364_, v_a_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_atom_3382_ = _args[0];
lean_object* v_and_3383_ = _args[1];
lean_object* v_or_3384_ = _args[2];
lean_object* v_e_3385_ = _args[3];
lean_object* v_known_x3f_3386_ = _args[4];
lean_object* v_a_3387_ = _args[5];
lean_object* v___y_3388_ = _args[6];
lean_object* v___y_3389_ = _args[7];
lean_object* v___y_3390_ = _args[8];
lean_object* v___y_3391_ = _args[9];
lean_object* v___y_3392_ = _args[10];
lean_object* v___y_3393_ = _args[11];
lean_object* v___y_3394_ = _args[12];
lean_object* v___y_3395_ = _args[13];
lean_object* v___y_3396_ = _args[14];
lean_object* v___y_3397_ = _args[15];
lean_object* v___y_3398_ = _args[16];
lean_object* v___y_3399_ = _args[17];
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3382_, v_and_3383_, v_or_3384_, v_e_3385_, v_known_x3f_3386_, v_a_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
lean_dec(v___y_3390_);
lean_dec(v___y_3389_);
lean_dec(v___y_3388_);
lean_dec(v_a_3387_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(lean_object* v_e_3407_, lean_object* v_supported_3408_, lean_object* v_a_3409_, lean_object* v_a_3410_, lean_object* v_a_3411_, lean_object* v_a_3412_, lean_object* v_a_3413_, lean_object* v_a_3414_, lean_object* v_a_3415_, lean_object* v_a_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_){
_start:
{
lean_object* v___x_3426_; uint8_t v___x_3427_; 
v___x_3426_ = l_Lean_Expr_cleanupAnnotations(v_e_3407_);
v___x_3427_ = l_Lean_Expr_isApp(v___x_3426_);
if (v___x_3427_ == 0)
{
lean_dec_ref(v___x_3426_);
lean_dec_ref(v_supported_3408_);
lean_dec_ref(v_e_3407_);
goto v___jp_3422_;
}
else
{
lean_object* v___x_3428_; uint8_t v___x_3429_; 
v___x_3428_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3426_);
lean_dec_ref(v___x_3426_);
v___x_3429_ = l_Lean_Expr_isApp(v___x_3428_);
if (v___x_3429_ == 0)
{
lean_dec_ref(v___x_3428_);
lean_dec_ref(v_supported_3408_);
lean_dec_ref(v_e_3407_);
goto v___jp_3422_;
}
else
{
lean_object* v___x_3430_; lean_object* v___x_3431_; uint8_t v___x_3432_; 
v___x_3430_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3428_);
lean_dec_ref(v___x_3428_);
v___x_3431_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3432_ = l_Lean_Expr_isConstOf(v___x_3430_, v___x_3431_);
lean_dec_ref(v___x_3430_);
if (v___x_3432_ == 0)
{
lean_dec_ref(v_supported_3408_);
lean_dec_ref(v_e_3407_);
goto v___jp_3422_;
}
else
{
lean_object* v___f_3433_; lean_object* v___f_3434_; lean_object* v___f_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___f_3433_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__1));
v___f_3434_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__2));
v___f_3435_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___lam__2), 2, 1);
lean_closure_set(v___f_3435_, 0, v_supported_3408_);
v___x_3436_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___closed__3));
v___x_3437_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v___x_3436_, v___f_3433_, v___f_3434_, v_e_3407_, v___f_3435_, v_a_3409_, v_a_3410_, v_a_3411_, v_a_3412_, v_a_3413_, v_a_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_, v_a_3419_, v_a_3420_);
if (lean_obj_tag(v___x_3437_) == 0)
{
lean_object* v_a_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3451_; 
v_a_3438_ = lean_ctor_get(v___x_3437_, 0);
v_isSharedCheck_3451_ = !lean_is_exclusive(v___x_3437_);
if (v_isSharedCheck_3451_ == 0)
{
v___x_3440_ = v___x_3437_;
v_isShared_3441_ = v_isSharedCheck_3451_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_a_3438_);
lean_dec(v___x_3437_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3451_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
if (lean_obj_tag(v_a_3438_) == 0)
{
lean_object* v___x_3442_; lean_object* v___x_3444_; 
lean_dec_ref_known(v_a_3438_, 5);
v___x_3442_ = lean_box(v___x_3432_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 0, v___x_3442_);
v___x_3444_ = v___x_3440_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v___x_3442_);
v___x_3444_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
return v___x_3444_;
}
}
else
{
uint8_t v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3449_; 
v___x_3446_ = 0;
v___x_3447_ = lean_box(v___x_3446_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 0, v___x_3447_);
v___x_3449_ = v___x_3440_;
goto v_reusejp_3448_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v___x_3447_);
v___x_3449_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3448_;
}
v_reusejp_3448_:
{
return v___x_3449_;
}
}
}
}
else
{
lean_object* v_a_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3459_; 
v_a_3452_ = lean_ctor_get(v___x_3437_, 0);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3437_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3454_ = v___x_3437_;
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_a_3452_);
lean_dec(v___x_3437_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3457_; 
if (v_isShared_3455_ == 0)
{
v___x_3457_ = v___x_3454_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_a_3452_);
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
}
}
v___jp_3422_:
{
uint8_t v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; 
v___x_3423_ = 1;
v___x_3424_ = lean_box(v___x_3423_);
v___x_3425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3424_);
return v___x_3425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct___boxed(lean_object* v_e_3460_, lean_object* v_supported_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_){
_start:
{
lean_object* v_res_3475_; 
v_res_3475_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct(v_e_3460_, v_supported_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_, v_a_3471_, v_a_3472_, v_a_3473_);
lean_dec(v_a_3473_);
lean_dec_ref(v_a_3472_);
lean_dec(v_a_3471_);
lean_dec_ref(v_a_3470_);
lean_dec(v_a_3469_);
lean_dec_ref(v_a_3468_);
lean_dec(v_a_3467_);
lean_dec_ref(v_a_3466_);
lean_dec(v_a_3465_);
lean_dec(v_a_3464_);
lean_dec(v_a_3463_);
lean_dec(v_a_3462_);
return v_res_3475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(lean_object* v_00_u03c3_3476_, lean_object* v_inst_3477_, lean_object* v_atom_3478_, lean_object* v_and_3479_, lean_object* v_or_3480_, lean_object* v_e_3481_, lean_object* v_known_x3f_3482_, lean_object* v_a_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
lean_object* v___x_3496_; 
v___x_3496_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___redArg(v_atom_3478_, v_and_3479_, v_or_3480_, v_e_3481_, v_known_x3f_3482_, v_a_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_);
return v___x_3496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3497_ = _args[0];
lean_object* v_inst_3498_ = _args[1];
lean_object* v_atom_3499_ = _args[2];
lean_object* v_and_3500_ = _args[3];
lean_object* v_or_3501_ = _args[4];
lean_object* v_e_3502_ = _args[5];
lean_object* v_known_x3f_3503_ = _args[6];
lean_object* v_a_3504_ = _args[7];
lean_object* v___y_3505_ = _args[8];
lean_object* v___y_3506_ = _args[9];
lean_object* v___y_3507_ = _args[10];
lean_object* v___y_3508_ = _args[11];
lean_object* v___y_3509_ = _args[12];
lean_object* v___y_3510_ = _args[13];
lean_object* v___y_3511_ = _args[14];
lean_object* v___y_3512_ = _args[15];
lean_object* v___y_3513_ = _args[16];
lean_object* v___y_3514_ = _args[17];
lean_object* v___y_3515_ = _args[18];
lean_object* v___y_3516_ = _args[19];
_start:
{
lean_object* v_res_3517_; 
v_res_3517_ = l_Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0(v_00_u03c3_3497_, v_inst_3498_, v_atom_3499_, v_and_3500_, v_or_3501_, v_e_3502_, v_known_x3f_3503_, v_a_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_);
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
lean_dec(v_a_3504_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(lean_object* v_00_u03c3_3518_, lean_object* v_inst_3519_, lean_object* v_atom_3520_, lean_object* v_and_3521_, lean_object* v_or_3522_, lean_object* v_skip_x3f_3523_, lean_object* v_skipConjunct_x3f_3524_, lean_object* v_finishOr_x3f_3525_, lean_object* v_e_3526_, lean_object* v_a_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_){
_start:
{
lean_object* v___x_3540_; 
v___x_3540_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg(v_atom_3520_, v_and_3521_, v_or_3522_, v_skip_x3f_3523_, v_skipConjunct_x3f_3524_, v_finishOr_x3f_3525_, v_e_3526_, v_a_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_, v___y_3537_, v___y_3538_);
return v___x_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_3541_ = _args[0];
lean_object* v_inst_3542_ = _args[1];
lean_object* v_atom_3543_ = _args[2];
lean_object* v_and_3544_ = _args[3];
lean_object* v_or_3545_ = _args[4];
lean_object* v_skip_x3f_3546_ = _args[5];
lean_object* v_skipConjunct_x3f_3547_ = _args[6];
lean_object* v_finishOr_x3f_3548_ = _args[7];
lean_object* v_e_3549_ = _args[8];
lean_object* v_a_3550_ = _args[9];
lean_object* v___y_3551_ = _args[10];
lean_object* v___y_3552_ = _args[11];
lean_object* v___y_3553_ = _args[12];
lean_object* v___y_3554_ = _args[13];
lean_object* v___y_3555_ = _args[14];
lean_object* v___y_3556_ = _args[15];
lean_object* v___y_3557_ = _args[16];
lean_object* v___y_3558_ = _args[17];
lean_object* v___y_3559_ = _args[18];
lean_object* v___y_3560_ = _args[19];
lean_object* v___y_3561_ = _args[20];
lean_object* v___y_3562_ = _args[21];
_start:
{
lean_object* v_res_3563_; 
v_res_3563_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0(v_00_u03c3_3541_, v_inst_3542_, v_atom_3543_, v_and_3544_, v_or_3545_, v_skip_x3f_3546_, v_skipConjunct_x3f_3547_, v_finishOr_x3f_3548_, v_e_3549_, v_a_3550_, v___y_3551_, v___y_3552_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_);
lean_dec(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3557_);
lean_dec_ref(v___y_3556_);
lean_dec(v___y_3555_);
lean_dec_ref(v___y_3554_);
lean_dec(v___y_3553_);
lean_dec(v___y_3552_);
lean_dec(v___y_3551_);
lean_dec(v_a_3550_);
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3564_, lean_object* v_m_3565_, lean_object* v_a_3566_, lean_object* v_b_3567_){
_start:
{
lean_object* v___x_3568_; 
v___x_3568_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v_m_3565_, v_a_3566_, v_b_3567_);
return v___x_3568_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3569_, lean_object* v_m_3570_, lean_object* v_a_3571_){
_start:
{
lean_object* v___x_3572_; 
v___x_3572_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_m_3570_, v_a_3571_);
return v___x_3572_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3573_, lean_object* v_m_3574_, lean_object* v_a_3575_){
_start:
{
lean_object* v_res_3576_; 
v_res_3576_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2(v_00_u03b2_3573_, v_m_3574_, v_a_3575_);
lean_dec_ref(v_a_3575_);
lean_dec_ref(v_m_3574_);
return v_res_3576_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3577_, lean_object* v_a_3578_, lean_object* v_x_3579_){
_start:
{
uint8_t v___x_3580_; 
v___x_3580_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___redArg(v_a_3578_, v_x_3579_);
return v___x_3580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_3581_, lean_object* v_a_3582_, lean_object* v_x_3583_){
_start:
{
uint8_t v_res_3584_; lean_object* v_r_3585_; 
v_res_3584_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_3581_, v_a_3582_, v_x_3583_);
lean_dec(v_x_3583_);
lean_dec_ref(v_a_3582_);
v_r_3585_ = lean_box(v_res_3584_);
return v_r_3585_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3586_, lean_object* v_data_3587_){
_start:
{
lean_object* v___x_3588_; 
v___x_3588_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3___redArg(v_data_3587_);
return v___x_3588_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_3589_, lean_object* v_a_3590_, lean_object* v_b_3591_, lean_object* v_x_3592_){
_start:
{
lean_object* v___x_3593_; 
v___x_3593_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__4___redArg(v_a_3590_, v_b_3591_, v_x_3592_);
return v___x_3593_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_3594_, lean_object* v_a_3595_, lean_object* v_x_3596_){
_start:
{
lean_object* v___x_3597_; 
v___x_3597_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___redArg(v_a_3595_, v_x_3596_);
return v___x_3597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_00_u03b2_3598_, lean_object* v_a_3599_, lean_object* v_x_3600_){
_start:
{
lean_object* v_res_3601_; 
v_res_3601_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2_spec__6(v_00_u03b2_3598_, v_a_3599_, v_x_3600_);
lean_dec(v_x_3600_);
lean_dec_ref(v_a_3599_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_3602_, lean_object* v_i_3603_, lean_object* v_source_3604_, lean_object* v_target_3605_){
_start:
{
lean_object* v___x_3606_; 
v___x_3606_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_i_3603_, v_source_3604_, v_target_3605_);
return v___x_3606_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_3607_, lean_object* v_x_3608_, lean_object* v_x_3609_){
_start:
{
lean_object* v___x_3610_; 
v___x_3610_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1_spec__3_spec__4_spec__6___redArg(v_x_3608_, v_x_3609_);
return v___x_3610_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(uint8_t v_a_3611_, uint8_t v_lia_3612_, lean_object* v_x_3613_){
_start:
{
lean_object* v_ordered_3614_; 
v_ordered_3614_ = lean_ctor_get(v_x_3613_, 0);
if (lean_obj_tag(v_ordered_3614_) == 0)
{
return v_a_3611_;
}
else
{
return v_lia_3612_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed(lean_object* v_a_3615_, lean_object* v_lia_3616_, lean_object* v_x_3617_){
_start:
{
uint8_t v_a_81414__boxed_3618_; uint8_t v_lia_boxed_3619_; uint8_t v_res_3620_; lean_object* v_r_3621_; 
v_a_81414__boxed_3618_ = lean_unbox(v_a_3615_);
v_lia_boxed_3619_ = lean_unbox(v_lia_3616_);
v_res_3620_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0(v_a_81414__boxed_3618_, v_lia_boxed_3619_, v_x_3617_);
lean_dec_ref(v_x_3617_);
v_r_3621_ = lean_box(v_res_3620_);
return v_r_3621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(lean_object* v_a_3622_, lean_object* v_e_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_){
_start:
{
lean_object* v___x_3637_; 
v___x_3637_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_atomEntries(v_a_3622_, v_e_3623_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_);
return v___x_3637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed(lean_object* v_a_3638_, lean_object* v_e_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_){
_start:
{
lean_object* v_res_3653_; 
v_res_3653_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1(v_a_3638_, v_e_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_);
lean_dec(v___y_3651_);
lean_dec_ref(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec(v___y_3645_);
lean_dec_ref(v___y_3644_);
lean_dec(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec(v___y_3640_);
return v_res_3653_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(lean_object* v_msg_3654_){
_start:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_instInhabitedAdmission;
v___x_3656_ = lean_panic_fn_borrowed(v___x_3655_, v_msg_3654_);
return v___x_3656_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3660_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__2));
v___x_3661_ = lean_unsigned_to_nat(11u);
v___x_3662_ = lean_unsigned_to_nat(163u);
v___x_3663_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__1));
v___x_3664_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__0));
v___x_3665_ = l_mkPanicMessageWithDecl(v___x_3664_, v___x_3663_, v___x_3662_, v___x_3661_, v___x_3660_);
return v___x_3665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(lean_object* v_a_3666_, lean_object* v_x_3667_){
_start:
{
if (lean_obj_tag(v_x_3667_) == 0)
{
lean_object* v___x_3668_; lean_object* v___x_3669_; 
v___x_3668_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___closed__3);
v___x_3669_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2_spec__5(v___x_3668_);
return v___x_3669_;
}
else
{
lean_object* v_key_3670_; lean_object* v_value_3671_; lean_object* v_tail_3672_; uint8_t v___x_3673_; 
v_key_3670_ = lean_ctor_get(v_x_3667_, 0);
v_value_3671_ = lean_ctor_get(v_x_3667_, 1);
v_tail_3672_ = lean_ctor_get(v_x_3667_, 2);
v___x_3673_ = l_Lean_ExprStructEq_beq(v_key_3670_, v_a_3666_);
if (v___x_3673_ == 0)
{
v_x_3667_ = v_tail_3672_;
goto _start;
}
else
{
lean_inc(v_value_3671_);
return v_value_3671_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2___boxed(lean_object* v_a_3675_, lean_object* v_x_3676_){
_start:
{
lean_object* v_res_3677_; 
v_res_3677_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3675_, v_x_3676_);
lean_dec(v_x_3676_);
lean_dec_ref(v_a_3675_);
return v_res_3677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(lean_object* v_m_3678_, lean_object* v_a_3679_){
_start:
{
lean_object* v_buckets_3680_; lean_object* v___x_3681_; uint64_t v___x_3682_; uint64_t v___x_3683_; uint64_t v___x_3684_; uint64_t v_fold_3685_; uint64_t v___x_3686_; uint64_t v___x_3687_; uint64_t v___x_3688_; size_t v___x_3689_; size_t v___x_3690_; size_t v___x_3691_; size_t v___x_3692_; size_t v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; 
v_buckets_3680_ = lean_ctor_get(v_m_3678_, 1);
v___x_3681_ = lean_array_get_size(v_buckets_3680_);
v___x_3682_ = l_Lean_ExprStructEq_hash(v_a_3679_);
v___x_3683_ = 32ULL;
v___x_3684_ = lean_uint64_shift_right(v___x_3682_, v___x_3683_);
v_fold_3685_ = lean_uint64_xor(v___x_3682_, v___x_3684_);
v___x_3686_ = 16ULL;
v___x_3687_ = lean_uint64_shift_right(v_fold_3685_, v___x_3686_);
v___x_3688_ = lean_uint64_xor(v_fold_3685_, v___x_3687_);
v___x_3689_ = lean_uint64_to_usize(v___x_3688_);
v___x_3690_ = lean_usize_of_nat(v___x_3681_);
v___x_3691_ = ((size_t)1ULL);
v___x_3692_ = lean_usize_sub(v___x_3690_, v___x_3691_);
v___x_3693_ = lean_usize_land(v___x_3689_, v___x_3692_);
v___x_3694_ = lean_array_uget_borrowed(v_buckets_3680_, v___x_3693_);
v___x_3695_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1_spec__2(v_a_3679_, v___x_3694_);
return v___x_3695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1___boxed(lean_object* v_m_3696_, lean_object* v_a_3697_){
_start:
{
lean_object* v_res_3698_; 
v_res_3698_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_m_3696_, v_a_3697_);
lean_dec_ref(v_a_3697_);
lean_dec_ref(v_m_3696_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(lean_object* v_val_3699_, lean_object* v_empty_3700_, lean_object* v_c_3701_){
_start:
{
lean_object* v___x_3702_; uint8_t v_conjunct_3703_; uint8_t v___x_3704_; uint8_t v___x_3705_; 
v___x_3702_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3699_, v_c_3701_);
v_conjunct_3703_ = lean_ctor_get_uint8(v___x_3702_, 1);
lean_dec_ref(v___x_3702_);
v___x_3704_ = 0;
v___x_3705_ = l_Lean_instBEqLBool_beq(v_conjunct_3703_, v___x_3704_);
if (v___x_3705_ == 0)
{
lean_object* v___x_3706_; 
lean_dec(v_empty_3700_);
v___x_3706_ = lean_box(0);
return v___x_3706_;
}
else
{
lean_object* v___x_3707_; 
v___x_3707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3707_, 0, v_empty_3700_);
return v___x_3707_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed(lean_object* v_val_3708_, lean_object* v_empty_3709_, lean_object* v_c_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2(v_val_3708_, v_empty_3709_, v_c_3710_);
lean_dec_ref(v_c_3710_);
lean_dec_ref(v_val_3708_);
return v_res_3711_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(lean_object* v_val_3712_, lean_object* v_sub_3713_){
_start:
{
lean_object* v___x_3714_; 
v___x_3714_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v_val_3712_, v_sub_3713_);
if (lean_obj_tag(v___x_3714_) == 0)
{
uint8_t v___x_3715_; 
v___x_3715_ = 0;
return v___x_3715_;
}
else
{
lean_object* v_val_3716_; uint8_t v_supported_3717_; 
v_val_3716_ = lean_ctor_get(v___x_3714_, 0);
lean_inc(v_val_3716_);
lean_dec_ref_known(v___x_3714_, 1);
v_supported_3717_ = lean_ctor_get_uint8(v_val_3716_, 0);
lean_dec(v_val_3716_);
return v_supported_3717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed(lean_object* v_val_3718_, lean_object* v_sub_3719_){
_start:
{
uint8_t v_res_3720_; lean_object* v_r_3721_; 
v_res_3720_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0(v_val_3718_, v_sub_3719_);
lean_dec_ref(v_sub_3719_);
lean_dec_ref(v_val_3718_);
v_r_3721_ = lean_box(v_res_3720_);
return v_r_3721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(lean_object* v_canContribute_3722_, lean_object* v_admitConjunct_3723_, lean_object* v_e_3724_, lean_object* v_a_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_){
_start:
{
uint8_t v_supported_3740_; lean_object* v___y_3741_; lean_object* v___x_3748_; lean_object* v_fst_3750_; lean_object* v_snd_3751_; lean_object* v___y_3759_; lean_object* v___x_3762_; 
v___x_3748_ = lean_st_ref_get(v_a_3725_);
v___x_3762_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3748_, v_e_3724_);
lean_dec(v___x_3748_);
if (lean_obj_tag(v___x_3762_) == 1)
{
lean_object* v_val_3763_; lean_object* v___x_3765_; uint8_t v_isShared_3766_; uint8_t v_isSharedCheck_3770_; 
lean_dec_ref(v_e_3724_);
lean_dec_ref(v_admitConjunct_3723_);
lean_dec_ref(v_canContribute_3722_);
v_val_3763_ = lean_ctor_get(v___x_3762_, 0);
v_isSharedCheck_3770_ = !lean_is_exclusive(v___x_3762_);
if (v_isSharedCheck_3770_ == 0)
{
v___x_3765_ = v___x_3762_;
v_isShared_3766_ = v_isSharedCheck_3770_;
goto v_resetjp_3764_;
}
else
{
lean_inc(v_val_3763_);
lean_dec(v___x_3762_);
v___x_3765_ = lean_box(0);
v_isShared_3766_ = v_isSharedCheck_3770_;
goto v_resetjp_3764_;
}
v_resetjp_3764_:
{
lean_object* v___x_3768_; 
if (v_isShared_3766_ == 0)
{
lean_ctor_set_tag(v___x_3765_, 0);
v___x_3768_ = v___x_3765_;
goto v_reusejp_3767_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v_val_3763_);
v___x_3768_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3767_;
}
v_reusejp_3767_:
{
return v___x_3768_;
}
}
}
else
{
lean_object* v___x_3771_; uint8_t v___x_3772_; 
lean_dec(v___x_3762_);
v___x_3771_ = l_Lean_Expr_cleanupAnnotations(v_e_3724_);
v___x_3772_ = l_Lean_Expr_isApp(v___x_3771_);
if (v___x_3772_ == 0)
{
lean_dec_ref(v___x_3771_);
lean_dec_ref(v_admitConjunct_3723_);
v___y_3759_ = v_a_3725_;
goto v___jp_3758_;
}
else
{
lean_object* v___x_3773_; uint8_t v___x_3774_; 
v___x_3773_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3771_);
v___x_3774_ = l_Lean_Expr_isApp(v___x_3773_);
if (v___x_3774_ == 0)
{
lean_dec_ref(v___x_3773_);
lean_dec_ref(v___x_3771_);
lean_dec_ref(v_admitConjunct_3723_);
v___y_3759_ = v_a_3725_;
goto v___jp_3758_;
}
else
{
lean_object* v_arg_3775_; lean_object* v_arg_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; uint8_t v___x_3779_; 
v_arg_3775_ = lean_ctor_get(v___x_3771_, 1);
lean_inc_ref(v_arg_3775_);
lean_dec_ref(v___x_3771_);
v_arg_3776_ = lean_ctor_get(v___x_3773_, 1);
lean_inc_ref(v_arg_3776_);
v___x_3777_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3773_);
lean_dec_ref(v___x_3773_);
v___x_3778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3779_ = l_Lean_Expr_isConstOf(v___x_3777_, v___x_3778_);
if (v___x_3779_ == 0)
{
lean_object* v___x_3780_; uint8_t v___x_3781_; 
v___x_3780_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3781_ = l_Lean_Expr_isConstOf(v___x_3777_, v___x_3780_);
lean_dec_ref(v___x_3777_);
if (v___x_3781_ == 0)
{
lean_dec_ref(v_arg_3776_);
lean_dec_ref(v_arg_3775_);
lean_dec_ref(v_admitConjunct_3723_);
v___y_3759_ = v_a_3725_;
goto v___jp_3758_;
}
else
{
lean_object* v___x_3782_; 
lean_inc_ref(v_admitConjunct_3723_);
lean_inc_ref(v_canContribute_3722_);
v___x_3782_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3722_, v_admitConjunct_3723_, v_arg_3776_, v_a_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
if (lean_obj_tag(v___x_3782_) == 0)
{
lean_object* v_a_3783_; lean_object* v___x_3784_; 
v_a_3783_ = lean_ctor_get(v___x_3782_, 0);
lean_inc(v_a_3783_);
lean_dec_ref_known(v___x_3782_, 1);
v___x_3784_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3722_, v_admitConjunct_3723_, v_arg_3775_, v_a_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
if (lean_obj_tag(v___x_3784_) == 0)
{
uint8_t v___x_3785_; 
v___x_3785_ = lean_unbox(v_a_3783_);
if (v___x_3785_ == 0)
{
lean_object* v_a_3786_; uint8_t v___x_3787_; 
lean_dec(v_a_3783_);
v_a_3786_ = lean_ctor_get(v___x_3784_, 0);
lean_inc(v_a_3786_);
lean_dec_ref_known(v___x_3784_, 1);
v___x_3787_ = lean_unbox(v_a_3786_);
lean_dec(v_a_3786_);
v_supported_3740_ = v___x_3787_;
v___y_3741_ = v_a_3725_;
goto v___jp_3739_;
}
else
{
uint8_t v___x_3788_; 
lean_dec_ref_known(v___x_3784_, 1);
v___x_3788_ = lean_unbox(v_a_3783_);
lean_dec(v_a_3783_);
v_supported_3740_ = v___x_3788_;
v___y_3741_ = v_a_3725_;
goto v___jp_3739_;
}
}
else
{
lean_object* v_a_3789_; lean_object* v___x_3791_; uint8_t v_isShared_3792_; uint8_t v_isSharedCheck_3796_; 
lean_dec(v_a_3783_);
lean_dec_ref(v_e_3724_);
v_a_3789_ = lean_ctor_get(v___x_3784_, 0);
v_isSharedCheck_3796_ = !lean_is_exclusive(v___x_3784_);
if (v_isSharedCheck_3796_ == 0)
{
v___x_3791_ = v___x_3784_;
v_isShared_3792_ = v_isSharedCheck_3796_;
goto v_resetjp_3790_;
}
else
{
lean_inc(v_a_3789_);
lean_dec(v___x_3784_);
v___x_3791_ = lean_box(0);
v_isShared_3792_ = v_isSharedCheck_3796_;
goto v_resetjp_3790_;
}
v_resetjp_3790_:
{
lean_object* v___x_3794_; 
if (v_isShared_3792_ == 0)
{
v___x_3794_ = v___x_3791_;
goto v_reusejp_3793_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v_a_3789_);
v___x_3794_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3793_;
}
v_reusejp_3793_:
{
return v___x_3794_;
}
}
}
}
else
{
lean_object* v_a_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3804_; 
lean_dec_ref(v_arg_3775_);
lean_dec_ref(v_e_3724_);
lean_dec_ref(v_admitConjunct_3723_);
lean_dec_ref(v_canContribute_3722_);
v_a_3797_ = lean_ctor_get(v___x_3782_, 0);
v_isSharedCheck_3804_ = !lean_is_exclusive(v___x_3782_);
if (v_isSharedCheck_3804_ == 0)
{
v___x_3799_ = v___x_3782_;
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_a_3797_);
lean_dec(v___x_3782_);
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
}
else
{
uint32_t v___x_3805_; uint32_t v___x_3806_; uint8_t v___x_3807_; 
lean_dec_ref(v___x_3777_);
v___x_3805_ = l_Lean_Expr_approxDepth(v_arg_3776_);
v___x_3806_ = l_Lean_Expr_approxDepth(v_arg_3775_);
v___x_3807_ = lean_uint32_dec_le(v___x_3805_, v___x_3806_);
if (v___x_3807_ == 0)
{
v_fst_3750_ = v_arg_3775_;
v_snd_3751_ = v_arg_3776_;
goto v___jp_3749_;
}
else
{
v_fst_3750_ = v_arg_3776_;
v_snd_3751_ = v_arg_3775_;
goto v___jp_3749_;
}
}
}
}
}
v___jp_3739_:
{
uint8_t v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; 
v___x_3742_ = 2;
v___x_3743_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3743_, 0, v_supported_3740_);
lean_ctor_set_uint8(v___x_3743_, 1, v___x_3742_);
v___x_3744_ = lean_st_ref_take(v___y_3741_);
lean_inc_ref(v___x_3743_);
v___x_3745_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3744_, v_e_3724_, v___x_3743_);
v___x_3746_ = lean_st_ref_put(v___y_3741_, v___x_3745_);
v___x_3747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3747_, 0, v___x_3743_);
return v___x_3747_;
}
v___jp_3749_:
{
lean_object* v___x_3752_; 
lean_inc_ref(v_admitConjunct_3723_);
lean_inc_ref(v_canContribute_3722_);
v___x_3752_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3722_, v_admitConjunct_3723_, v_fst_3750_, v_a_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
if (lean_obj_tag(v___x_3752_) == 0)
{
lean_object* v_a_3753_; uint8_t v_supported_3754_; 
v_a_3753_ = lean_ctor_get(v___x_3752_, 0);
lean_inc(v_a_3753_);
lean_dec_ref_known(v___x_3752_, 1);
v_supported_3754_ = lean_ctor_get_uint8(v_a_3753_, 0);
lean_dec(v_a_3753_);
if (v_supported_3754_ == 0)
{
lean_dec_ref(v_snd_3751_);
lean_dec_ref(v_admitConjunct_3723_);
lean_dec_ref(v_canContribute_3722_);
v_supported_3740_ = v_supported_3754_;
v___y_3741_ = v_a_3725_;
goto v___jp_3739_;
}
else
{
lean_object* v___x_3755_; 
v___x_3755_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3722_, v_admitConjunct_3723_, v_snd_3751_, v_a_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_, v___y_3737_);
if (lean_obj_tag(v___x_3755_) == 0)
{
lean_object* v_a_3756_; uint8_t v_supported_3757_; 
v_a_3756_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_a_3756_);
lean_dec_ref_known(v___x_3755_, 1);
v_supported_3757_ = lean_ctor_get_uint8(v_a_3756_, 0);
lean_dec(v_a_3756_);
v_supported_3740_ = v_supported_3757_;
v___y_3741_ = v_a_3725_;
goto v___jp_3739_;
}
else
{
lean_dec_ref(v_e_3724_);
return v___x_3755_;
}
}
}
else
{
lean_dec_ref(v_snd_3751_);
lean_dec_ref(v_e_3724_);
lean_dec_ref(v_admitConjunct_3723_);
lean_dec_ref(v_canContribute_3722_);
return v___x_3752_;
}
}
v___jp_3758_:
{
lean_object* v___x_3760_; uint8_t v___x_3761_; 
lean_inc_ref(v_e_3724_);
v___x_3760_ = lean_apply_1(v_canContribute_3722_, v_e_3724_);
v___x_3761_ = lean_unbox(v___x_3760_);
v_supported_3740_ = v___x_3761_;
v___y_3741_ = v___y_3759_;
goto v___jp_3739_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(lean_object* v_canContribute_3808_, lean_object* v_admitConjunct_3809_, lean_object* v_c_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_){
_start:
{
lean_object* v___x_3825_; 
lean_inc_ref(v_c_3810_);
lean_inc_ref(v_admitConjunct_3809_);
v___x_3825_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3808_, v_admitConjunct_3809_, v_c_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_);
if (lean_obj_tag(v___x_3825_) == 0)
{
lean_object* v_a_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3868_; 
v_a_3826_ = lean_ctor_get(v___x_3825_, 0);
v_isSharedCheck_3868_ = !lean_is_exclusive(v___x_3825_);
if (v_isSharedCheck_3868_ == 0)
{
v___x_3828_ = v___x_3825_;
v_isShared_3829_ = v_isSharedCheck_3868_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_a_3826_);
lean_dec(v___x_3825_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3868_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
uint8_t v_supported_3830_; 
v_supported_3830_ = lean_ctor_get_uint8(v_a_3826_, 0);
if (v_supported_3830_ == 0)
{
lean_object* v___x_3831_; lean_object* v___x_3833_; 
lean_dec(v_a_3826_);
lean_dec_ref(v_c_3810_);
lean_dec_ref(v_admitConjunct_3809_);
v___x_3831_ = lean_box(v_supported_3830_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 0, v___x_3831_);
v___x_3833_ = v___x_3828_;
goto v_reusejp_3832_;
}
else
{
lean_object* v_reuseFailAlloc_3834_; 
v_reuseFailAlloc_3834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3834_, 0, v___x_3831_);
v___x_3833_ = v_reuseFailAlloc_3834_;
goto v_reusejp_3832_;
}
v_reusejp_3832_:
{
return v___x_3833_;
}
}
else
{
uint8_t v_conjunct_3835_; lean_object* v___x_3837_; uint8_t v_isShared_3838_; uint8_t v_isSharedCheck_3867_; 
v_conjunct_3835_ = lean_ctor_get_uint8(v_a_3826_, 1);
v_isSharedCheck_3867_ = !lean_is_exclusive(v_a_3826_);
if (v_isSharedCheck_3867_ == 0)
{
v___x_3837_ = v_a_3826_;
v_isShared_3838_ = v_isSharedCheck_3867_;
goto v_resetjp_3836_;
}
else
{
lean_dec(v_a_3826_);
v___x_3837_ = lean_box(0);
v_isShared_3838_ = v_isSharedCheck_3867_;
goto v_resetjp_3836_;
}
v_resetjp_3836_:
{
switch(v_conjunct_3835_)
{
case 0:
{
uint8_t v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3842_; 
lean_del_object(v___x_3837_);
lean_dec_ref(v_c_3810_);
lean_dec_ref(v_admitConjunct_3809_);
v___x_3839_ = 0;
v___x_3840_ = lean_box(v___x_3839_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 0, v___x_3840_);
v___x_3842_ = v___x_3828_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v___x_3840_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
case 1:
{
lean_object* v___x_3844_; lean_object* v___x_3846_; 
lean_del_object(v___x_3837_);
lean_dec_ref(v_c_3810_);
lean_dec_ref(v_admitConjunct_3809_);
v___x_3844_ = lean_box(v_supported_3830_);
if (v_isShared_3829_ == 0)
{
lean_ctor_set(v___x_3828_, 0, v___x_3844_);
v___x_3846_ = v___x_3828_;
goto v_reusejp_3845_;
}
else
{
lean_object* v_reuseFailAlloc_3847_; 
v_reuseFailAlloc_3847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3847_, 0, v___x_3844_);
v___x_3846_ = v_reuseFailAlloc_3847_;
goto v_reusejp_3845_;
}
v_reusejp_3845_:
{
return v___x_3846_;
}
}
default: 
{
lean_object* v___x_3848_; lean_object* v___f_3849_; lean_object* v___x_3850_; 
lean_del_object(v___x_3828_);
v___x_3848_ = lean_st_ref_get(v___y_3811_);
v___f_3849_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3849_, 0, v___x_3848_);
lean_inc(v___y_3823_);
lean_inc_ref(v___y_3822_);
lean_inc(v___y_3821_);
lean_inc_ref(v___y_3820_);
lean_inc(v___y_3819_);
lean_inc_ref(v___y_3818_);
lean_inc(v___y_3817_);
lean_inc_ref(v___y_3816_);
lean_inc(v___y_3815_);
lean_inc(v___y_3814_);
lean_inc(v___y_3813_);
lean_inc(v___y_3812_);
lean_inc_ref(v_c_3810_);
v___x_3850_ = lean_apply_15(v_admitConjunct_3809_, v_c_3810_, v___f_3849_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_, lean_box(0));
if (lean_obj_tag(v___x_3850_) == 0)
{
lean_object* v_a_3851_; lean_object* v___x_3853_; uint8_t v_isShared_3854_; uint8_t v_isSharedCheck_3866_; 
v_a_3851_ = lean_ctor_get(v___x_3850_, 0);
v_isSharedCheck_3866_ = !lean_is_exclusive(v___x_3850_);
if (v_isSharedCheck_3866_ == 0)
{
v___x_3853_ = v___x_3850_;
v_isShared_3854_ = v_isSharedCheck_3866_;
goto v_resetjp_3852_;
}
else
{
lean_inc(v_a_3851_);
lean_dec(v___x_3850_);
v___x_3853_ = lean_box(0);
v_isShared_3854_ = v_isSharedCheck_3866_;
goto v_resetjp_3852_;
}
v_resetjp_3852_:
{
lean_object* v___x_3855_; uint8_t v___x_3856_; uint8_t v___x_3857_; lean_object* v___x_3859_; 
v___x_3855_ = lean_st_ref_take(v___y_3811_);
v___x_3856_ = lean_unbox(v_a_3851_);
v___x_3857_ = l_Lean_Bool_toLBool(v___x_3856_);
if (v_isShared_3838_ == 0)
{
v___x_3859_ = v___x_3837_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3865_; 
v_reuseFailAlloc_3865_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_3865_, 0, v_supported_3830_);
v___x_3859_ = v_reuseFailAlloc_3865_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3863_; 
lean_ctor_set_uint8(v___x_3859_, 1, v___x_3857_);
v___x_3860_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3855_, v_c_3810_, v___x_3859_);
v___x_3861_ = lean_st_ref_put(v___y_3811_, v___x_3860_);
if (v_isShared_3854_ == 0)
{
v___x_3863_ = v___x_3853_;
goto v_reusejp_3862_;
}
else
{
lean_object* v_reuseFailAlloc_3864_; 
v_reuseFailAlloc_3864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3864_, 0, v_a_3851_);
v___x_3863_ = v_reuseFailAlloc_3864_;
goto v_reusejp_3862_;
}
v_reusejp_3862_:
{
return v___x_3863_;
}
}
}
}
else
{
lean_del_object(v___x_3837_);
lean_dec_ref(v_c_3810_);
return v___x_3850_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3869_; lean_object* v___x_3871_; uint8_t v_isShared_3872_; uint8_t v_isSharedCheck_3876_; 
lean_dec_ref(v_c_3810_);
lean_dec_ref(v_admitConjunct_3809_);
v_a_3869_ = lean_ctor_get(v___x_3825_, 0);
v_isSharedCheck_3876_ = !lean_is_exclusive(v___x_3825_);
if (v_isSharedCheck_3876_ == 0)
{
v___x_3871_ = v___x_3825_;
v_isShared_3872_ = v_isSharedCheck_3876_;
goto v_resetjp_3870_;
}
else
{
lean_inc(v_a_3869_);
lean_dec(v___x_3825_);
v___x_3871_ = lean_box(0);
v_isShared_3872_ = v_isSharedCheck_3876_;
goto v_resetjp_3870_;
}
v_resetjp_3870_:
{
lean_object* v___x_3874_; 
if (v_isShared_3872_ == 0)
{
v___x_3874_ = v___x_3871_;
goto v_reusejp_3873_;
}
else
{
lean_object* v_reuseFailAlloc_3875_; 
v_reuseFailAlloc_3875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3875_, 0, v_a_3869_);
v___x_3874_ = v_reuseFailAlloc_3875_;
goto v_reusejp_3873_;
}
v_reusejp_3873_:
{
return v___x_3874_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1___boxed(lean_object** _args){
lean_object* v_canContribute_3877_ = _args[0];
lean_object* v_admitConjunct_3878_ = _args[1];
lean_object* v_c_3879_ = _args[2];
lean_object* v___y_3880_ = _args[3];
lean_object* v___y_3881_ = _args[4];
lean_object* v___y_3882_ = _args[5];
lean_object* v___y_3883_ = _args[6];
lean_object* v___y_3884_ = _args[7];
lean_object* v___y_3885_ = _args[8];
lean_object* v___y_3886_ = _args[9];
lean_object* v___y_3887_ = _args[10];
lean_object* v___y_3888_ = _args[11];
lean_object* v___y_3889_ = _args[12];
lean_object* v___y_3890_ = _args[13];
lean_object* v___y_3891_ = _args[14];
lean_object* v___y_3892_ = _args[15];
lean_object* v___y_3893_ = _args[16];
_start:
{
lean_object* v_res_3894_; 
v_res_3894_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___lam__1(v_canContribute_3877_, v_admitConjunct_3878_, v_c_3879_, v___y_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_, v___y_3887_, v___y_3888_, v___y_3889_, v___y_3890_, v___y_3891_, v___y_3892_);
lean_dec(v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v___y_3890_);
lean_dec_ref(v___y_3889_);
lean_dec(v___y_3888_);
lean_dec_ref(v___y_3887_);
lean_dec(v___y_3886_);
lean_dec_ref(v___y_3885_);
lean_dec(v___y_3884_);
lean_dec(v___y_3883_);
lean_dec(v___y_3882_);
lean_dec(v___y_3881_);
lean_dec(v___y_3880_);
return v_res_3894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_canContribute_3895_ = _args[0];
lean_object* v_admitConjunct_3896_ = _args[1];
lean_object* v_e_3897_ = _args[2];
lean_object* v_a_3898_ = _args[3];
lean_object* v___y_3899_ = _args[4];
lean_object* v___y_3900_ = _args[5];
lean_object* v___y_3901_ = _args[6];
lean_object* v___y_3902_ = _args[7];
lean_object* v___y_3903_ = _args[8];
lean_object* v___y_3904_ = _args[9];
lean_object* v___y_3905_ = _args[10];
lean_object* v___y_3906_ = _args[11];
lean_object* v___y_3907_ = _args[12];
lean_object* v___y_3908_ = _args[13];
lean_object* v___y_3909_ = _args[14];
lean_object* v___y_3910_ = _args[15];
lean_object* v___y_3911_ = _args[16];
_start:
{
lean_object* v_res_3912_; 
v_res_3912_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_3895_, v_admitConjunct_3896_, v_e_3897_, v_a_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_, v___y_3910_);
lean_dec(v___y_3910_);
lean_dec_ref(v___y_3909_);
lean_dec(v___y_3908_);
lean_dec_ref(v___y_3907_);
lean_dec(v___y_3906_);
lean_dec_ref(v___y_3905_);
lean_dec(v___y_3904_);
lean_dec_ref(v___y_3903_);
lean_dec(v___y_3902_);
lean_dec(v___y_3901_);
lean_dec(v___y_3900_);
lean_dec(v___y_3899_);
lean_dec(v_a_3898_);
return v_res_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(lean_object* v_val_3913_, lean_object* v_empty_3914_, lean_object* v_c_3915_){
_start:
{
lean_object* v___x_3916_; uint8_t v_supported_3917_; 
v___x_3916_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__1(v_val_3913_, v_c_3915_);
v_supported_3917_ = lean_ctor_get_uint8(v___x_3916_, 0);
lean_dec_ref(v___x_3916_);
if (v_supported_3917_ == 0)
{
lean_object* v___x_3918_; 
v___x_3918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3918_, 0, v_empty_3914_);
return v___x_3918_;
}
else
{
lean_object* v___x_3919_; 
lean_dec(v_empty_3914_);
v___x_3919_ = lean_box(0);
return v___x_3919_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed(lean_object* v_val_3920_, lean_object* v_empty_3921_, lean_object* v_c_3922_){
_start:
{
lean_object* v_res_3923_; 
v_res_3923_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1(v_val_3920_, v_empty_3921_, v_c_3922_);
lean_dec_ref(v_c_3922_);
lean_dec_ref(v_val_3920_);
return v_res_3923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(lean_object* v_atom_3924_, lean_object* v_and_3925_, lean_object* v_or_3926_, lean_object* v_skip_x3f_3927_, lean_object* v_skipConjunct_x3f_3928_, lean_object* v_finishOr_x3f_3929_, lean_object* v_e_3930_, lean_object* v_a_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_){
_start:
{
lean_object* v_a_3946_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v___x_3951_ = lean_st_ref_get(v_a_3931_);
v___x_3952_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__2___redArg(v___x_3951_, v_e_3930_);
lean_dec(v___x_3951_);
if (lean_obj_tag(v___x_3952_) == 0)
{
lean_object* v___x_3953_; 
lean_inc_ref(v_skip_x3f_3927_);
lean_inc_ref(v_e_3930_);
v___x_3953_ = lean_apply_1(v_skip_x3f_3927_, v_e_3930_);
if (lean_obj_tag(v___x_3953_) == 1)
{
lean_object* v_val_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3964_; 
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_dec_ref(v_atom_3924_);
v_val_3954_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3964_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3964_ == 0)
{
v___x_3956_ = v___x_3953_;
v_isShared_3957_ = v_isSharedCheck_3964_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_val_3954_);
lean_dec(v___x_3953_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3964_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3962_; 
v___x_3958_ = lean_st_ref_take(v_a_3931_);
lean_inc(v_val_3954_);
v___x_3959_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3958_, v_e_3930_, v_val_3954_);
v___x_3960_ = lean_st_ref_put(v_a_3931_, v___x_3959_);
if (v_isShared_3957_ == 0)
{
lean_ctor_set_tag(v___x_3956_, 0);
v___x_3962_ = v___x_3956_;
goto v_reusejp_3961_;
}
else
{
lean_object* v_reuseFailAlloc_3963_; 
v_reuseFailAlloc_3963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3963_, 0, v_val_3954_);
v___x_3962_ = v_reuseFailAlloc_3963_;
goto v_reusejp_3961_;
}
v_reusejp_3961_:
{
return v___x_3962_;
}
}
}
else
{
lean_object* v___x_3965_; uint8_t v___x_3966_; 
lean_dec(v___x_3953_);
v___x_3965_ = l_Lean_Expr_cleanupAnnotations(v_e_3930_);
v___x_3966_ = l_Lean_Expr_isApp(v___x_3965_);
if (v___x_3966_ == 0)
{
lean_object* v___x_3967_; 
lean_dec_ref(v___x_3965_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc_ref(v___y_3940_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
lean_inc(v___y_3937_);
lean_inc_ref(v___y_3936_);
lean_inc(v___y_3935_);
lean_inc(v___y_3934_);
lean_inc(v___y_3933_);
lean_inc(v___y_3932_);
lean_inc_ref(v_e_3930_);
v___x_3967_ = lean_apply_14(v_atom_3924_, v_e_3930_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, lean_box(0));
if (lean_obj_tag(v___x_3967_) == 0)
{
lean_object* v_a_3968_; 
v_a_3968_ = lean_ctor_get(v___x_3967_, 0);
lean_inc(v_a_3968_);
lean_dec_ref_known(v___x_3967_, 1);
v_a_3946_ = v_a_3968_;
goto v___jp_3945_;
}
else
{
lean_dec_ref(v_e_3930_);
return v___x_3967_;
}
}
else
{
lean_object* v___x_3969_; uint8_t v___x_3970_; 
v___x_3969_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3965_);
v___x_3970_ = l_Lean_Expr_isApp(v___x_3969_);
if (v___x_3970_ == 0)
{
lean_object* v___x_3971_; 
lean_dec_ref(v___x_3969_);
lean_dec_ref(v___x_3965_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc_ref(v___y_3940_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
lean_inc(v___y_3937_);
lean_inc_ref(v___y_3936_);
lean_inc(v___y_3935_);
lean_inc(v___y_3934_);
lean_inc(v___y_3933_);
lean_inc(v___y_3932_);
lean_inc_ref(v_e_3930_);
v___x_3971_ = lean_apply_14(v_atom_3924_, v_e_3930_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, lean_box(0));
if (lean_obj_tag(v___x_3971_) == 0)
{
lean_object* v_a_3972_; 
v_a_3972_ = lean_ctor_get(v___x_3971_, 0);
lean_inc(v_a_3972_);
lean_dec_ref_known(v___x_3971_, 1);
v_a_3946_ = v_a_3972_;
goto v___jp_3945_;
}
else
{
lean_dec_ref(v_e_3930_);
return v___x_3971_;
}
}
else
{
lean_object* v_arg_3973_; lean_object* v_arg_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; uint8_t v___x_3977_; 
v_arg_3973_ = lean_ctor_get(v___x_3965_, 1);
lean_inc_ref(v_arg_3973_);
lean_dec_ref(v___x_3965_);
v_arg_3974_ = lean_ctor_get(v___x_3969_, 1);
lean_inc_ref(v_arg_3974_);
v___x_3975_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3969_);
lean_dec_ref(v___x_3969_);
v___x_3976_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__1));
v___x_3977_ = l_Lean_Expr_isConstOf(v___x_3975_, v___x_3976_);
if (v___x_3977_ == 0)
{
lean_object* v___x_3978_; uint8_t v___x_3979_; 
v___x_3978_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0___redArg___closed__3));
v___x_3979_ = l_Lean_Expr_isConstOf(v___x_3975_, v___x_3978_);
lean_dec_ref(v___x_3975_);
if (v___x_3979_ == 0)
{
lean_object* v___x_3980_; 
lean_dec_ref(v_arg_3974_);
lean_dec_ref(v_arg_3973_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
lean_inc_ref(v___y_3940_);
lean_inc(v___y_3939_);
lean_inc_ref(v___y_3938_);
lean_inc(v___y_3937_);
lean_inc_ref(v___y_3936_);
lean_inc(v___y_3935_);
lean_inc(v___y_3934_);
lean_inc(v___y_3933_);
lean_inc(v___y_3932_);
lean_inc_ref(v_e_3930_);
v___x_3980_ = lean_apply_14(v_atom_3924_, v_e_3930_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_, lean_box(0));
if (lean_obj_tag(v___x_3980_) == 0)
{
lean_object* v_a_3981_; 
v_a_3981_ = lean_ctor_get(v___x_3980_, 0);
lean_inc(v_a_3981_);
lean_dec_ref_known(v___x_3980_, 1);
v_a_3946_ = v_a_3981_;
goto v___jp_3945_;
}
else
{
lean_dec_ref(v_e_3930_);
return v___x_3980_;
}
}
else
{
lean_object* v___x_3982_; 
lean_inc_ref(v_finishOr_x3f_3929_);
lean_inc_ref(v_skip_x3f_3927_);
lean_inc(v_or_3926_);
lean_inc(v_and_3925_);
lean_inc_ref(v_atom_3924_);
lean_inc_ref(v_skipConjunct_x3f_3928_);
v___x_3982_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3928_, v_atom_3924_, v_and_3925_, v_or_3926_, v_skip_x3f_3927_, v_finishOr_x3f_3929_, v_arg_3974_, v_a_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_);
if (lean_obj_tag(v___x_3982_) == 0)
{
lean_object* v_a_3983_; lean_object* v___x_3984_; 
v_a_3983_ = lean_ctor_get(v___x_3982_, 0);
lean_inc(v_a_3983_);
lean_dec_ref_known(v___x_3982_, 1);
lean_inc(v_and_3925_);
v___x_3984_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_3928_, v_atom_3924_, v_and_3925_, v_or_3926_, v_skip_x3f_3927_, v_finishOr_x3f_3929_, v_arg_3973_, v_a_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_);
if (lean_obj_tag(v___x_3984_) == 0)
{
lean_object* v_a_3985_; lean_object* v___x_3986_; 
v_a_3985_ = lean_ctor_get(v___x_3984_, 0);
lean_inc(v_a_3985_);
lean_dec_ref_known(v___x_3984_, 1);
v___x_3986_ = lean_apply_2(v_and_3925_, v_a_3983_, v_a_3985_);
v_a_3946_ = v___x_3986_;
goto v___jp_3945_;
}
else
{
lean_dec(v_a_3983_);
lean_dec_ref(v_e_3930_);
lean_dec(v_and_3925_);
return v___x_3984_;
}
}
else
{
lean_dec_ref(v_arg_3973_);
lean_dec_ref(v_e_3930_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_dec_ref(v_atom_3924_);
return v___x_3982_;
}
}
}
else
{
lean_object* v___x_3987_; 
lean_dec_ref(v___x_3975_);
lean_inc_ref(v_finishOr_x3f_3929_);
lean_inc_ref(v_skipConjunct_x3f_3928_);
lean_inc_ref(v_skip_x3f_3927_);
lean_inc(v_or_3926_);
lean_inc(v_and_3925_);
lean_inc_ref(v_atom_3924_);
v___x_3987_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3924_, v_and_3925_, v_or_3926_, v_skip_x3f_3927_, v_skipConjunct_x3f_3928_, v_finishOr_x3f_3929_, v_arg_3974_, v_a_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_);
if (lean_obj_tag(v___x_3987_) == 0)
{
lean_object* v_a_3988_; lean_object* v___x_3989_; 
v_a_3988_ = lean_ctor_get(v___x_3987_, 0);
lean_inc_n(v_a_3988_, 2);
lean_dec_ref_known(v___x_3987_, 1);
lean_inc_ref(v_finishOr_x3f_3929_);
v___x_3989_ = lean_apply_1(v_finishOr_x3f_3929_, v_a_3988_);
if (lean_obj_tag(v___x_3989_) == 1)
{
lean_object* v_val_3990_; 
lean_dec(v_a_3988_);
lean_dec_ref(v_arg_3973_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_dec_ref(v_atom_3924_);
v_val_3990_ = lean_ctor_get(v___x_3989_, 0);
lean_inc(v_val_3990_);
lean_dec_ref_known(v___x_3989_, 1);
v_a_3946_ = v_val_3990_;
goto v___jp_3945_;
}
else
{
lean_object* v___x_3991_; 
lean_dec(v___x_3989_);
lean_inc(v_or_3926_);
v___x_3991_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_3924_, v_and_3925_, v_or_3926_, v_skip_x3f_3927_, v_skipConjunct_x3f_3928_, v_finishOr_x3f_3929_, v_arg_3973_, v_a_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_, v___y_3941_, v___y_3942_, v___y_3943_);
if (lean_obj_tag(v___x_3991_) == 0)
{
lean_object* v_a_3992_; lean_object* v___x_3993_; 
v_a_3992_ = lean_ctor_get(v___x_3991_, 0);
lean_inc(v_a_3992_);
lean_dec_ref_known(v___x_3991_, 1);
v___x_3993_ = lean_apply_2(v_or_3926_, v_a_3988_, v_a_3992_);
v_a_3946_ = v___x_3993_;
goto v___jp_3945_;
}
else
{
lean_dec(v_a_3988_);
lean_dec_ref(v_e_3930_);
lean_dec(v_or_3926_);
return v___x_3991_;
}
}
}
else
{
lean_dec_ref(v_arg_3973_);
lean_dec_ref(v_e_3930_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_dec_ref(v_atom_3924_);
return v___x_3987_;
}
}
}
}
}
}
else
{
lean_object* v_val_3994_; lean_object* v___x_3996_; uint8_t v_isShared_3997_; uint8_t v_isSharedCheck_4001_; 
lean_dec_ref(v_e_3930_);
lean_dec_ref(v_finishOr_x3f_3929_);
lean_dec_ref(v_skipConjunct_x3f_3928_);
lean_dec_ref(v_skip_x3f_3927_);
lean_dec(v_or_3926_);
lean_dec(v_and_3925_);
lean_dec_ref(v_atom_3924_);
v_val_3994_ = lean_ctor_get(v___x_3952_, 0);
v_isSharedCheck_4001_ = !lean_is_exclusive(v___x_3952_);
if (v_isSharedCheck_4001_ == 0)
{
v___x_3996_ = v___x_3952_;
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
else
{
lean_inc(v_val_3994_);
lean_dec(v___x_3952_);
v___x_3996_ = lean_box(0);
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
v_resetjp_3995_:
{
lean_object* v___x_3999_; 
if (v_isShared_3997_ == 0)
{
lean_ctor_set_tag(v___x_3996_, 0);
v___x_3999_ = v___x_3996_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v_val_3994_);
v___x_3999_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
return v___x_3999_;
}
}
}
v___jp_3945_:
{
lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; 
v___x_3947_ = lean_st_ref_take(v_a_3931_);
lean_inc(v_a_3946_);
v___x_3948_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_3947_, v_e_3930_, v_a_3946_);
v___x_3949_ = lean_st_ref_put(v_a_3931_, v___x_3948_);
v___x_3950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3950_, 0, v_a_3946_);
return v___x_3950_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(lean_object* v_skipConjunct_x3f_4002_, lean_object* v_atom_4003_, lean_object* v_and_4004_, lean_object* v_or_4005_, lean_object* v_skip_x3f_4006_, lean_object* v_finishOr_x3f_4007_, lean_object* v_e_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_){
_start:
{
lean_object* v___x_4023_; 
lean_inc_ref(v_skipConjunct_x3f_4002_);
lean_inc_ref(v_e_4008_);
v___x_4023_ = lean_apply_1(v_skipConjunct_x3f_4002_, v_e_4008_);
if (lean_obj_tag(v___x_4023_) == 1)
{
lean_object* v_val_4024_; lean_object* v___x_4026_; uint8_t v_isShared_4027_; uint8_t v_isSharedCheck_4031_; 
lean_dec_ref(v_e_4008_);
lean_dec_ref(v_finishOr_x3f_4007_);
lean_dec_ref(v_skip_x3f_4006_);
lean_dec(v_or_4005_);
lean_dec(v_and_4004_);
lean_dec_ref(v_atom_4003_);
lean_dec_ref(v_skipConjunct_x3f_4002_);
v_val_4024_ = lean_ctor_get(v___x_4023_, 0);
v_isSharedCheck_4031_ = !lean_is_exclusive(v___x_4023_);
if (v_isSharedCheck_4031_ == 0)
{
v___x_4026_ = v___x_4023_;
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
else
{
lean_inc(v_val_4024_);
lean_dec(v___x_4023_);
v___x_4026_ = lean_box(0);
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
v_resetjp_4025_:
{
lean_object* v___x_4029_; 
if (v_isShared_4027_ == 0)
{
lean_ctor_set_tag(v___x_4026_, 0);
v___x_4029_ = v___x_4026_;
goto v_reusejp_4028_;
}
else
{
lean_object* v_reuseFailAlloc_4030_; 
v_reuseFailAlloc_4030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4030_, 0, v_val_4024_);
v___x_4029_ = v_reuseFailAlloc_4030_;
goto v_reusejp_4028_;
}
v_reusejp_4028_:
{
return v___x_4029_;
}
}
}
else
{
lean_object* v___x_4032_; 
lean_dec(v___x_4023_);
v___x_4032_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4003_, v_and_4004_, v_or_4005_, v_skip_x3f_4006_, v_skipConjunct_x3f_4002_, v_finishOr_x3f_4007_, v_e_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_);
return v___x_4032_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_skipConjunct_x3f_4033_ = _args[0];
lean_object* v_atom_4034_ = _args[1];
lean_object* v_and_4035_ = _args[2];
lean_object* v_or_4036_ = _args[3];
lean_object* v_skip_x3f_4037_ = _args[4];
lean_object* v_finishOr_x3f_4038_ = _args[5];
lean_object* v_e_4039_ = _args[6];
lean_object* v___y_4040_ = _args[7];
lean_object* v___y_4041_ = _args[8];
lean_object* v___y_4042_ = _args[9];
lean_object* v___y_4043_ = _args[10];
lean_object* v___y_4044_ = _args[11];
lean_object* v___y_4045_ = _args[12];
lean_object* v___y_4046_ = _args[13];
lean_object* v___y_4047_ = _args[14];
lean_object* v___y_4048_ = _args[15];
lean_object* v___y_4049_ = _args[16];
lean_object* v___y_4050_ = _args[17];
lean_object* v___y_4051_ = _args[18];
lean_object* v___y_4052_ = _args[19];
lean_object* v___y_4053_ = _args[20];
_start:
{
lean_object* v_res_4054_; 
v_res_4054_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___lam__0(v_skipConjunct_x3f_4033_, v_atom_4034_, v_and_4035_, v_or_4036_, v_skip_x3f_4037_, v_finishOr_x3f_4038_, v_e_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
lean_dec(v___y_4048_);
lean_dec_ref(v___y_4047_);
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
lean_dec(v___y_4044_);
lean_dec(v___y_4043_);
lean_dec(v___y_4042_);
lean_dec(v___y_4041_);
lean_dec(v___y_4040_);
return v_res_4054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_atom_4055_ = _args[0];
lean_object* v_and_4056_ = _args[1];
lean_object* v_or_4057_ = _args[2];
lean_object* v_skip_x3f_4058_ = _args[3];
lean_object* v_skipConjunct_x3f_4059_ = _args[4];
lean_object* v_finishOr_x3f_4060_ = _args[5];
lean_object* v_e_4061_ = _args[6];
lean_object* v_a_4062_ = _args[7];
lean_object* v___y_4063_ = _args[8];
lean_object* v___y_4064_ = _args[9];
lean_object* v___y_4065_ = _args[10];
lean_object* v___y_4066_ = _args[11];
lean_object* v___y_4067_ = _args[12];
lean_object* v___y_4068_ = _args[13];
lean_object* v___y_4069_ = _args[14];
lean_object* v___y_4070_ = _args[15];
lean_object* v___y_4071_ = _args[16];
lean_object* v___y_4072_ = _args[17];
lean_object* v___y_4073_ = _args[18];
lean_object* v___y_4074_ = _args[19];
lean_object* v___y_4075_ = _args[20];
_start:
{
lean_object* v_res_4076_; 
v_res_4076_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4055_, v_and_4056_, v_or_4057_, v_skip_x3f_4058_, v_skipConjunct_x3f_4059_, v_finishOr_x3f_4060_, v_e_4061_, v_a_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_);
lean_dec(v___y_4074_);
lean_dec_ref(v___y_4073_);
lean_dec(v___y_4072_);
lean_dec_ref(v___y_4071_);
lean_dec(v___y_4070_);
lean_dec_ref(v___y_4069_);
lean_dec(v___y_4068_);
lean_dec_ref(v___y_4067_);
lean_dec(v___y_4066_);
lean_dec(v___y_4065_);
lean_dec(v___y_4064_);
lean_dec(v___y_4063_);
lean_dec(v_a_4062_);
return v_res_4076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(lean_object* v_00_u03c3_4077_, lean_object* v_inst_4078_, lean_object* v_atom_4079_, lean_object* v_and_4080_, lean_object* v_or_4081_, lean_object* v_skip_x3f_4082_, lean_object* v_skipConjunct_x3f_4083_, lean_object* v_finishOr_x3f_4084_, lean_object* v_e_4085_, lean_object* v_a_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_){
_start:
{
lean_object* v___x_4100_; 
v___x_4100_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___redArg(v_atom_4079_, v_and_4080_, v_or_4081_, v_skip_x3f_4082_, v_skipConjunct_x3f_4083_, v_finishOr_x3f_4084_, v_e_4085_, v_a_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_);
return v___x_4100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03c3_4101_ = _args[0];
lean_object* v_inst_4102_ = _args[1];
lean_object* v_atom_4103_ = _args[2];
lean_object* v_and_4104_ = _args[3];
lean_object* v_or_4105_ = _args[4];
lean_object* v_skip_x3f_4106_ = _args[5];
lean_object* v_skipConjunct_x3f_4107_ = _args[6];
lean_object* v_finishOr_x3f_4108_ = _args[7];
lean_object* v_e_4109_ = _args[8];
lean_object* v_a_4110_ = _args[9];
lean_object* v___y_4111_ = _args[10];
lean_object* v___y_4112_ = _args[11];
lean_object* v___y_4113_ = _args[12];
lean_object* v___y_4114_ = _args[13];
lean_object* v___y_4115_ = _args[14];
lean_object* v___y_4116_ = _args[15];
lean_object* v___y_4117_ = _args[16];
lean_object* v___y_4118_ = _args[17];
lean_object* v___y_4119_ = _args[18];
lean_object* v___y_4120_ = _args[19];
lean_object* v___y_4121_ = _args[20];
lean_object* v___y_4122_ = _args[21];
lean_object* v___y_4123_ = _args[22];
_start:
{
lean_object* v_res_4124_; 
v_res_4124_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2(v_00_u03c3_4101_, v_inst_4102_, v_atom_4103_, v_and_4104_, v_or_4105_, v_skip_x3f_4106_, v_skipConjunct_x3f_4107_, v_finishOr_x3f_4108_, v_e_4109_, v_a_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec(v___y_4118_);
lean_dec_ref(v___y_4117_);
lean_dec(v___y_4116_);
lean_dec_ref(v___y_4115_);
lean_dec(v___y_4114_);
lean_dec(v___y_4113_);
lean_dec(v___y_4112_);
lean_dec(v___y_4111_);
lean_dec(v_a_4110_);
return v_res_4124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0(lean_object* v_isEmpty_4125_, lean_object* v_empty_4126_, lean_object* v_x_4127_){
_start:
{
lean_object* v___x_4128_; uint8_t v___x_4129_; 
v___x_4128_ = lean_apply_1(v_isEmpty_4125_, v_x_4127_);
v___x_4129_ = lean_unbox(v___x_4128_);
if (v___x_4129_ == 0)
{
lean_object* v___x_4130_; 
lean_dec(v_empty_4126_);
v___x_4130_ = lean_box(0);
return v___x_4130_;
}
else
{
lean_object* v___x_4131_; 
v___x_4131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4131_, 0, v_empty_4126_);
return v___x_4131_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___x_4132_ = lean_box(0);
v___x_4133_ = lean_unsigned_to_nat(16u);
v___x_4134_ = lean_mk_array(v___x_4133_, v___x_4132_);
return v___x_4134_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; 
v___x_4135_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__0);
v___x_4136_ = lean_unsigned_to_nat(0u);
v___x_4137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4137_, 0, v___x_4136_);
lean_ctor_set(v___x_4137_, 1, v___x_4135_);
return v___x_4137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(lean_object* v_x_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_){
_start:
{
lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v___x_4152_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4153_ = lean_st_mk_ref(v___x_4152_);
lean_inc(v___y_4150_);
lean_inc_ref(v___y_4149_);
lean_inc(v___y_4148_);
lean_inc_ref(v___y_4147_);
lean_inc(v___y_4146_);
lean_inc_ref(v___y_4145_);
lean_inc(v___y_4144_);
lean_inc_ref(v___y_4143_);
lean_inc(v___y_4142_);
lean_inc(v___y_4141_);
lean_inc(v___y_4140_);
lean_inc(v___y_4139_);
lean_inc(v___x_4153_);
v___x_4154_ = lean_apply_14(v_x_4138_, v___x_4153_, v___y_4139_, v___y_4140_, v___y_4141_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, lean_box(0));
if (lean_obj_tag(v___x_4154_) == 0)
{
lean_object* v_a_4155_; lean_object* v___x_4157_; uint8_t v_isShared_4158_; uint8_t v_isSharedCheck_4164_; 
v_a_4155_ = lean_ctor_get(v___x_4154_, 0);
v_isSharedCheck_4164_ = !lean_is_exclusive(v___x_4154_);
if (v_isSharedCheck_4164_ == 0)
{
v___x_4157_ = v___x_4154_;
v_isShared_4158_ = v_isSharedCheck_4164_;
goto v_resetjp_4156_;
}
else
{
lean_inc(v_a_4155_);
lean_dec(v___x_4154_);
v___x_4157_ = lean_box(0);
v_isShared_4158_ = v_isSharedCheck_4164_;
goto v_resetjp_4156_;
}
v_resetjp_4156_:
{
lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4162_; 
v___x_4159_ = lean_st_ref_get(v___x_4153_);
lean_dec(v___x_4153_);
v___x_4160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4160_, 0, v_a_4155_);
lean_ctor_set(v___x_4160_, 1, v___x_4159_);
if (v_isShared_4158_ == 0)
{
lean_ctor_set(v___x_4157_, 0, v___x_4160_);
v___x_4162_ = v___x_4157_;
goto v_reusejp_4161_;
}
else
{
lean_object* v_reuseFailAlloc_4163_; 
v_reuseFailAlloc_4163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4163_, 0, v___x_4160_);
v___x_4162_ = v_reuseFailAlloc_4163_;
goto v_reusejp_4161_;
}
v_reusejp_4161_:
{
return v___x_4162_;
}
}
}
else
{
lean_object* v_a_4165_; lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4172_; 
lean_dec(v___x_4153_);
v_a_4165_ = lean_ctor_get(v___x_4154_, 0);
v_isSharedCheck_4172_ = !lean_is_exclusive(v___x_4154_);
if (v_isSharedCheck_4172_ == 0)
{
v___x_4167_ = v___x_4154_;
v_isShared_4168_ = v_isSharedCheck_4172_;
goto v_resetjp_4166_;
}
else
{
lean_inc(v_a_4165_);
lean_dec(v___x_4154_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4172_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
lean_object* v___x_4170_; 
if (v_isShared_4168_ == 0)
{
v___x_4170_ = v___x_4167_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4171_; 
v_reuseFailAlloc_4171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4171_, 0, v_a_4165_);
v___x_4170_ = v_reuseFailAlloc_4171_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
return v___x_4170_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___boxed(lean_object* v_x_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_){
_start:
{
lean_object* v_res_4187_; 
v_res_4187_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_, v___y_4185_);
lean_dec(v___y_4185_);
lean_dec_ref(v___y_4184_);
lean_dec(v___y_4183_);
lean_dec_ref(v___y_4182_);
lean_dec(v___y_4181_);
lean_dec_ref(v___y_4180_);
lean_dec(v___y_4179_);
lean_dec_ref(v___y_4178_);
lean_dec(v___y_4177_);
lean_dec(v___y_4176_);
lean_dec(v___y_4175_);
lean_dec(v___y_4174_);
return v_res_4187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(lean_object* v_canContribute_4188_, lean_object* v_empty_4189_, lean_object* v_isEmpty_4190_, lean_object* v_atom_4191_, lean_object* v_and_4192_, lean_object* v_or_4193_, lean_object* v_e_4194_, lean_object* v_admitConjunct_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_){
_start:
{
lean_object* v_finishOr_x3f_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; 
lean_inc(v_empty_4189_);
v_finishOr_x3f_4209_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__0), 3, 2);
lean_closure_set(v_finishOr_x3f_4209_, 0, v_isEmpty_4190_);
lean_closure_set(v_finishOr_x3f_4209_, 1, v_empty_4189_);
v___x_4210_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4211_ = lean_st_mk_ref(v___x_4210_);
lean_inc_ref(v_e_4194_);
v___x_4212_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_inspect___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__0(v_canContribute_4188_, v_admitConjunct_4195_, v_e_4194_, v___x_4211_, v___y_4196_, v___y_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_);
if (lean_obj_tag(v___x_4212_) == 0)
{
lean_object* v_a_4213_; lean_object* v___x_4215_; uint8_t v_isShared_4216_; uint8_t v_isSharedCheck_4228_; 
v_a_4213_ = lean_ctor_get(v___x_4212_, 0);
v_isSharedCheck_4228_ = !lean_is_exclusive(v___x_4212_);
if (v_isSharedCheck_4228_ == 0)
{
v___x_4215_ = v___x_4212_;
v_isShared_4216_ = v_isSharedCheck_4228_;
goto v_resetjp_4214_;
}
else
{
lean_inc(v_a_4213_);
lean_dec(v___x_4212_);
v___x_4215_ = lean_box(0);
v_isShared_4216_ = v_isSharedCheck_4228_;
goto v_resetjp_4214_;
}
v_resetjp_4214_:
{
lean_object* v___x_4217_; uint8_t v_supported_4218_; 
v___x_4217_ = lean_st_ref_get(v___x_4211_);
lean_dec(v___x_4211_);
v_supported_4218_ = lean_ctor_get_uint8(v_a_4213_, 0);
lean_dec(v_a_4213_);
if (v_supported_4218_ == 0)
{
lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4222_; 
lean_dec(v___x_4217_);
lean_dec_ref(v_finishOr_x3f_4209_);
lean_dec(v_or_4193_);
lean_dec(v_and_4192_);
lean_dec_ref(v_atom_4191_);
lean_inc(v_empty_4189_);
v___x_4219_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldCachedM___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_admitConjunct_spec__0_spec__0_spec__1___redArg(v___x_4210_, v_e_4194_, v_empty_4189_);
v___x_4220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4220_, 0, v_empty_4189_);
lean_ctor_set(v___x_4220_, 1, v___x_4219_);
if (v_isShared_4216_ == 0)
{
lean_ctor_set(v___x_4215_, 0, v___x_4220_);
v___x_4222_ = v___x_4215_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v___x_4220_);
v___x_4222_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
return v___x_4222_;
}
}
else
{
lean_object* v_skip_x3f_4224_; lean_object* v_skipConjunct_x3f_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; 
lean_del_object(v___x_4215_);
lean_inc(v_empty_4189_);
lean_inc(v___x_4217_);
v_skip_x3f_4224_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v_skip_x3f_4224_, 0, v___x_4217_);
lean_closure_set(v_skip_x3f_4224_, 1, v_empty_4189_);
v_skipConjunct_x3f_4225_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v_skipConjunct_x3f_4225_, 0, v___x_4217_);
lean_closure_set(v_skipConjunct_x3f_4225_, 1, v_empty_4189_);
v___x_4226_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_visit___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__2___boxed), 23, 9);
lean_closure_set(v___x_4226_, 0, lean_box(0));
lean_closure_set(v___x_4226_, 1, lean_box(0));
lean_closure_set(v___x_4226_, 2, v_atom_4191_);
lean_closure_set(v___x_4226_, 3, v_and_4192_);
lean_closure_set(v___x_4226_, 4, v_or_4193_);
lean_closure_set(v___x_4226_, 5, v_skip_x3f_4224_);
lean_closure_set(v___x_4226_, 6, v_skipConjunct_x3f_4225_);
lean_closure_set(v___x_4226_, 7, v_finishOr_x3f_4209_);
lean_closure_set(v___x_4226_, 8, v_e_4194_);
v___x_4227_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v___x_4226_, v___y_4196_, v___y_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_);
return v___x_4227_;
}
}
}
else
{
lean_object* v_a_4229_; lean_object* v___x_4231_; uint8_t v_isShared_4232_; uint8_t v_isSharedCheck_4236_; 
lean_dec(v___x_4211_);
lean_dec_ref(v_finishOr_x3f_4209_);
lean_dec_ref(v_e_4194_);
lean_dec(v_or_4193_);
lean_dec(v_and_4192_);
lean_dec_ref(v_atom_4191_);
lean_dec(v_empty_4189_);
v_a_4229_ = lean_ctor_get(v___x_4212_, 0);
v_isSharedCheck_4236_ = !lean_is_exclusive(v___x_4212_);
if (v_isSharedCheck_4236_ == 0)
{
v___x_4231_ = v___x_4212_;
v_isShared_4232_ = v_isSharedCheck_4236_;
goto v_resetjp_4230_;
}
else
{
lean_inc(v_a_4229_);
lean_dec(v___x_4212_);
v___x_4231_ = lean_box(0);
v_isShared_4232_ = v_isSharedCheck_4236_;
goto v_resetjp_4230_;
}
v_resetjp_4230_:
{
lean_object* v___x_4234_; 
if (v_isShared_4232_ == 0)
{
v___x_4234_ = v___x_4231_;
goto v_reusejp_4233_;
}
else
{
lean_object* v_reuseFailAlloc_4235_; 
v_reuseFailAlloc_4235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4235_, 0, v_a_4229_);
v___x_4234_ = v_reuseFailAlloc_4235_;
goto v_reusejp_4233_;
}
v_reusejp_4233_:
{
return v___x_4234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_canContribute_4237_ = _args[0];
lean_object* v_empty_4238_ = _args[1];
lean_object* v_isEmpty_4239_ = _args[2];
lean_object* v_atom_4240_ = _args[3];
lean_object* v_and_4241_ = _args[4];
lean_object* v_or_4242_ = _args[5];
lean_object* v_e_4243_ = _args[6];
lean_object* v_admitConjunct_4244_ = _args[7];
lean_object* v___y_4245_ = _args[8];
lean_object* v___y_4246_ = _args[9];
lean_object* v___y_4247_ = _args[10];
lean_object* v___y_4248_ = _args[11];
lean_object* v___y_4249_ = _args[12];
lean_object* v___y_4250_ = _args[13];
lean_object* v___y_4251_ = _args[14];
lean_object* v___y_4252_ = _args[15];
lean_object* v___y_4253_ = _args[16];
lean_object* v___y_4254_ = _args[17];
lean_object* v___y_4255_ = _args[18];
lean_object* v___y_4256_ = _args[19];
lean_object* v___y_4257_ = _args[20];
_start:
{
lean_object* v_res_4258_; 
v_res_4258_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4237_, v_empty_4238_, v_isEmpty_4239_, v_atom_4240_, v_and_4241_, v_or_4242_, v_e_4243_, v_admitConjunct_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_, v___y_4256_);
lean_dec(v___y_4256_);
lean_dec_ref(v___y_4255_);
lean_dec(v___y_4254_);
lean_dec_ref(v___y_4253_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
lean_dec(v___y_4248_);
lean_dec(v___y_4247_);
lean_dec(v___y_4246_);
lean_dec(v___y_4245_);
return v_res_4258_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(lean_object* v_a_4259_, lean_object* v_v_4260_, lean_object* v_sub_4261_){
_start:
{
lean_object* v___x_4262_; 
v___x_4262_ = l_Lean_Meta_Grind_Formula_Summary_find_x3f___redArg(v_a_4259_, v_sub_4261_);
if (lean_obj_tag(v___x_4262_) == 0)
{
lean_object* v___x_4263_; 
v___x_4263_ = lean_box(0);
return v___x_4263_;
}
else
{
lean_object* v_val_4264_; lean_object* v_lin_4265_; lean_object* v_k_4266_; lean_object* v___x_4267_; 
v_val_4264_ = lean_ctor_get(v___x_4262_, 0);
lean_inc(v_val_4264_);
lean_dec_ref_known(v___x_4262_, 1);
v_lin_4265_ = lean_ctor_get(v_v_4260_, 0);
v_k_4266_ = lean_ctor_get(v_v_4260_, 1);
v___x_4267_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_OrHull_0__Lean_Meta_Grind_Arith_Cutsat_Bounds_find_x3f(v_val_4264_, v_lin_4265_);
if (lean_obj_tag(v___x_4267_) == 0)
{
lean_object* v___x_4268_; 
v___x_4268_ = lean_box(0);
return v___x_4268_;
}
else
{
lean_object* v_val_4269_; lean_object* v___x_4271_; uint8_t v_isShared_4272_; uint8_t v_isSharedCheck_4281_; 
v_val_4269_ = lean_ctor_get(v___x_4267_, 0);
v_isSharedCheck_4281_ = !lean_is_exclusive(v___x_4267_);
if (v_isSharedCheck_4281_ == 0)
{
v___x_4271_ = v___x_4267_;
v_isShared_4272_ = v_isSharedCheck_4281_;
goto v_resetjp_4270_;
}
else
{
lean_inc(v_val_4269_);
lean_dec(v___x_4267_);
v___x_4271_ = lean_box(0);
v_isShared_4272_ = v_isSharedCheck_4281_;
goto v_resetjp_4270_;
}
v_resetjp_4270_:
{
lean_object* v_snd_4273_; lean_object* v_k_4274_; lean_object* v_atom_4275_; uint8_t v___x_4276_; 
v_snd_4273_ = lean_ctor_get(v_val_4269_, 1);
lean_inc(v_snd_4273_);
lean_dec(v_val_4269_);
v_k_4274_ = lean_ctor_get(v_snd_4273_, 1);
lean_inc(v_k_4274_);
v_atom_4275_ = lean_ctor_get(v_snd_4273_, 2);
lean_inc_ref(v_atom_4275_);
lean_dec(v_snd_4273_);
v___x_4276_ = lean_int_dec_le(v_k_4266_, v_k_4274_);
lean_dec(v_k_4274_);
if (v___x_4276_ == 0)
{
lean_object* v___x_4277_; 
lean_dec_ref(v_atom_4275_);
lean_del_object(v___x_4271_);
v___x_4277_ = lean_box(0);
return v___x_4277_;
}
else
{
lean_object* v___x_4279_; 
if (v_isShared_4272_ == 0)
{
lean_ctor_set(v___x_4271_, 0, v_atom_4275_);
v___x_4279_ = v___x_4271_;
goto v_reusejp_4278_;
}
else
{
lean_object* v_reuseFailAlloc_4280_; 
v_reuseFailAlloc_4280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4280_, 0, v_atom_4275_);
v___x_4279_ = v_reuseFailAlloc_4280_;
goto v_reusejp_4278_;
}
v_reusejp_4278_:
{
return v___x_4279_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed(lean_object* v_a_4282_, lean_object* v_v_4283_, lean_object* v_sub_4284_){
_start:
{
lean_object* v_res_4285_; 
v_res_4285_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0(v_a_4282_, v_v_4283_, v_sub_4284_);
lean_dec_ref(v_sub_4284_);
lean_dec_ref(v_v_4283_);
lean_dec_ref(v_a_4282_);
return v_res_4285_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(lean_object* v_a_4294_, lean_object* v_e_4295_, lean_object* v_init_4296_, lean_object* v_x_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_){
_start:
{
lean_object* v_d_4310_; 
if (lean_obj_tag(v_x_4297_) == 0)
{
lean_object* v_v_4313_; lean_object* v_l_4314_; lean_object* v_r_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___f_4318_; lean_object* v___x_4319_; 
v_v_4313_ = lean_ctor_get(v_x_4297_, 2);
lean_inc_n(v_v_4313_, 2);
v_l_4314_ = lean_ctor_get(v_x_4297_, 3);
lean_inc(v_l_4314_);
v_r_4315_ = lean_ctor_get(v_x_4297_, 4);
lean_inc(v_r_4315_);
lean_dec_ref_known(v_x_4297_, 5);
v___x_4316_ = lean_box(0);
v___x_4317_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
lean_inc_ref_n(v_a_4294_, 2);
v___f_4318_ = lean_alloc_closure((void*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4318_, 0, v_a_4294_);
lean_closure_set(v___f_4318_, 1, v_v_4313_);
lean_inc_ref(v_e_4295_);
v___x_4319_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4294_, v_e_4295_, v_init_4296_, v_l_4314_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_, v___y_4307_);
if (lean_obj_tag(v___x_4319_) == 0)
{
lean_object* v_a_4320_; 
v_a_4320_ = lean_ctor_get(v___x_4319_, 0);
lean_inc(v_a_4320_);
lean_dec_ref_known(v___x_4319_, 1);
if (lean_obj_tag(v_a_4320_) == 0)
{
lean_object* v_a_4321_; 
lean_dec_ref(v___f_4318_);
lean_dec(v_r_4315_);
lean_dec(v_v_4313_);
lean_dec_ref(v_e_4295_);
lean_dec_ref(v_a_4294_);
v_a_4321_ = lean_ctor_get(v_a_4320_, 0);
lean_inc(v_a_4321_);
lean_dec_ref_known(v_a_4320_, 1);
v_d_4310_ = v_a_4321_;
goto v___jp_4309_;
}
else
{
lean_object* v_lin_4322_; lean_object* v_k_4323_; lean_object* v___x_4325_; uint8_t v_isShared_4326_; uint8_t v_isSharedCheck_4354_; 
lean_dec_ref_known(v_a_4320_, 1);
v_lin_4322_ = lean_ctor_get(v_v_4313_, 0);
v_k_4323_ = lean_ctor_get(v_v_4313_, 1);
v_isSharedCheck_4354_ = !lean_is_exclusive(v_v_4313_);
if (v_isSharedCheck_4354_ == 0)
{
lean_object* v_unused_4355_; 
v_unused_4355_ = lean_ctor_get(v_v_4313_, 2);
lean_dec(v_unused_4355_);
v___x_4325_ = v_v_4313_;
v_isShared_4326_ = v_isSharedCheck_4354_;
goto v_resetjp_4324_;
}
else
{
lean_inc(v_k_4323_);
lean_inc(v_lin_4322_);
lean_dec(v_v_4313_);
v___x_4325_ = lean_box(0);
v_isShared_4326_ = v_isSharedCheck_4354_;
goto v_resetjp_4324_;
}
v_resetjp_4324_:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4330_; 
v___x_4327_ = l_Int_Internal_Linear_Poly_addConst(v_lin_4322_, v_k_4323_);
lean_dec(v_k_4323_);
lean_inc_ref(v_e_4295_);
v___x_4328_ = lean_alloc_ctor(17, 2, 0);
lean_ctor_set(v___x_4328_, 0, v_e_4295_);
lean_ctor_set(v___x_4328_, 1, v___f_4318_);
if (v_isShared_4326_ == 0)
{
lean_ctor_set(v___x_4325_, 2, v___x_4316_);
lean_ctor_set(v___x_4325_, 1, v___x_4328_);
lean_ctor_set(v___x_4325_, 0, v___x_4327_);
v___x_4330_ = v___x_4325_;
goto v_reusejp_4329_;
}
else
{
lean_object* v_reuseFailAlloc_4353_; 
v_reuseFailAlloc_4353_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4353_, 0, v___x_4327_);
lean_ctor_set(v_reuseFailAlloc_4353_, 1, v___x_4328_);
lean_ctor_set(v_reuseFailAlloc_4353_, 2, v___x_4316_);
v___x_4330_ = v_reuseFailAlloc_4353_;
goto v_reusejp_4329_;
}
v_reusejp_4329_:
{
lean_object* v___x_4331_; 
v___x_4331_ = lean_grind_cutsat_assert_le(v___x_4330_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_, v___y_4307_);
if (lean_obj_tag(v___x_4331_) == 0)
{
lean_object* v___x_4332_; 
lean_dec_ref_known(v___x_4331_, 1);
v___x_4332_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v___y_4298_, v___y_4306_);
if (lean_obj_tag(v___x_4332_) == 0)
{
lean_object* v_a_4333_; uint8_t v___x_4334_; 
v_a_4333_ = lean_ctor_get(v___x_4332_, 0);
lean_inc(v_a_4333_);
lean_dec_ref_known(v___x_4332_, 1);
v___x_4334_ = lean_unbox(v_a_4333_);
lean_dec(v_a_4333_);
if (v___x_4334_ == 0)
{
v_init_4296_ = v___x_4317_;
v_x_4297_ = v_r_4315_;
goto _start;
}
else
{
lean_object* v___x_4336_; 
lean_dec(v_r_4315_);
lean_dec_ref(v_e_4295_);
lean_dec_ref(v_a_4294_);
v___x_4336_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__2));
v_d_4310_ = v___x_4336_;
goto v___jp_4309_;
}
}
else
{
lean_object* v_a_4337_; lean_object* v___x_4339_; uint8_t v_isShared_4340_; uint8_t v_isSharedCheck_4344_; 
lean_dec(v_r_4315_);
lean_dec_ref(v_e_4295_);
lean_dec_ref(v_a_4294_);
v_a_4337_ = lean_ctor_get(v___x_4332_, 0);
v_isSharedCheck_4344_ = !lean_is_exclusive(v___x_4332_);
if (v_isSharedCheck_4344_ == 0)
{
v___x_4339_ = v___x_4332_;
v_isShared_4340_ = v_isSharedCheck_4344_;
goto v_resetjp_4338_;
}
else
{
lean_inc(v_a_4337_);
lean_dec(v___x_4332_);
v___x_4339_ = lean_box(0);
v_isShared_4340_ = v_isSharedCheck_4344_;
goto v_resetjp_4338_;
}
v_resetjp_4338_:
{
lean_object* v___x_4342_; 
if (v_isShared_4340_ == 0)
{
v___x_4342_ = v___x_4339_;
goto v_reusejp_4341_;
}
else
{
lean_object* v_reuseFailAlloc_4343_; 
v_reuseFailAlloc_4343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4343_, 0, v_a_4337_);
v___x_4342_ = v_reuseFailAlloc_4343_;
goto v_reusejp_4341_;
}
v_reusejp_4341_:
{
return v___x_4342_;
}
}
}
}
else
{
lean_object* v_a_4345_; lean_object* v___x_4347_; uint8_t v_isShared_4348_; uint8_t v_isSharedCheck_4352_; 
lean_dec(v_r_4315_);
lean_dec_ref(v_e_4295_);
lean_dec_ref(v_a_4294_);
v_a_4345_ = lean_ctor_get(v___x_4331_, 0);
v_isSharedCheck_4352_ = !lean_is_exclusive(v___x_4331_);
if (v_isSharedCheck_4352_ == 0)
{
v___x_4347_ = v___x_4331_;
v_isShared_4348_ = v_isSharedCheck_4352_;
goto v_resetjp_4346_;
}
else
{
lean_inc(v_a_4345_);
lean_dec(v___x_4331_);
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
}
}
}
else
{
lean_dec_ref(v___f_4318_);
lean_dec(v_r_4315_);
lean_dec(v_v_4313_);
lean_dec_ref(v_e_4295_);
lean_dec_ref(v_a_4294_);
return v___x_4319_;
}
}
else
{
lean_object* v___x_4356_; lean_object* v___x_4357_; 
lean_dec_ref(v_e_4295_);
lean_dec_ref(v_a_4294_);
v___x_4356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4356_, 0, v_init_4296_);
v___x_4357_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4357_, 0, v___x_4356_);
return v___x_4357_;
}
v___jp_4309_:
{
lean_object* v___x_4311_; lean_object* v___x_4312_; 
v___x_4311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4311_, 0, v_d_4310_);
v___x_4312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4312_, 0, v___x_4311_);
return v___x_4312_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___boxed(lean_object* v_a_4358_, lean_object* v_e_4359_, lean_object* v_init_4360_, lean_object* v_x_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_){
_start:
{
lean_object* v_res_4373_; 
v_res_4373_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4358_, v_e_4359_, v_init_4360_, v_x_4361_, v___y_4362_, v___y_4363_, v___y_4364_, v___y_4365_, v___y_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_);
lean_dec(v___y_4371_);
lean_dec_ref(v___y_4370_);
lean_dec(v___y_4369_);
lean_dec_ref(v___y_4368_);
lean_dec(v___y_4367_);
lean_dec_ref(v___y_4366_);
lean_dec(v___y_4365_);
lean_dec_ref(v___y_4364_);
lean_dec(v___y_4363_);
lean_dec(v___y_4362_);
return v_res_4373_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4(void){
_start:
{
lean_object* v___x_4378_; lean_object* v___x_4379_; 
v___x_4378_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4379_, 0, v___x_4378_);
lean_ctor_set(v___x_4379_, 1, v___x_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(lean_object* v_e_4380_, lean_object* v_a_4381_, lean_object* v_a_4382_, lean_object* v_a_4383_, lean_object* v_a_4384_, lean_object* v_a_4385_, lean_object* v_a_4386_, lean_object* v_a_4387_, lean_object* v_a_4388_, lean_object* v_a_4389_, lean_object* v_a_4390_){
_start:
{
lean_object* v___x_4392_; 
v___x_4392_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_4383_);
if (lean_obj_tag(v___x_4392_) == 0)
{
lean_object* v_a_4393_; lean_object* v___x_4395_; uint8_t v_isShared_4396_; uint8_t v_isSharedCheck_4499_; 
v_a_4393_ = lean_ctor_get(v___x_4392_, 0);
v_isSharedCheck_4499_ = !lean_is_exclusive(v___x_4392_);
if (v_isSharedCheck_4499_ == 0)
{
v___x_4395_ = v___x_4392_;
v_isShared_4396_ = v_isSharedCheck_4499_;
goto v_resetjp_4394_;
}
else
{
lean_inc(v_a_4393_);
lean_dec(v___x_4392_);
v___x_4395_ = lean_box(0);
v_isShared_4396_ = v_isSharedCheck_4499_;
goto v_resetjp_4394_;
}
v_resetjp_4394_:
{
uint8_t v_lia_4397_; 
v_lia_4397_ = lean_ctor_get_uint8(v_a_4393_, sizeof(void*)*18 + 25);
lean_dec(v_a_4393_);
if (v_lia_4397_ == 0)
{
lean_object* v___x_4398_; lean_object* v___x_4400_; 
lean_dec_ref(v_e_4380_);
v___x_4398_ = lean_box(0);
if (v_isShared_4396_ == 0)
{
lean_ctor_set(v___x_4395_, 0, v___x_4398_);
v___x_4400_ = v___x_4395_;
goto v_reusejp_4399_;
}
else
{
lean_object* v_reuseFailAlloc_4401_; 
v_reuseFailAlloc_4401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4401_, 0, v___x_4398_);
v___x_4400_ = v_reuseFailAlloc_4401_;
goto v_reusejp_4399_;
}
v_reusejp_4399_:
{
return v___x_4400_;
}
}
else
{
lean_object* v___x_4402_; 
lean_del_object(v___x_4395_);
v___x_4402_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_4381_, v_a_4389_);
if (lean_obj_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v___x_4405_; uint8_t v_isShared_4406_; uint8_t v_isSharedCheck_4490_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4490_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4490_ == 0)
{
v___x_4405_ = v___x_4402_;
v_isShared_4406_ = v_isSharedCheck_4490_;
goto v_resetjp_4404_;
}
else
{
lean_inc(v_a_4403_);
lean_dec(v___x_4402_);
v___x_4405_ = lean_box(0);
v_isShared_4406_ = v_isSharedCheck_4490_;
goto v_resetjp_4404_;
}
v_resetjp_4404_:
{
uint8_t v___x_4407_; 
v___x_4407_ = lean_unbox(v_a_4403_);
if (v___x_4407_ == 0)
{
lean_object* v___x_4408_; lean_object* v___f_4409_; lean_object* v___x_4410_; 
lean_del_object(v___x_4405_);
v___x_4408_ = lean_box(v_lia_4397_);
v___f_4409_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4409_, 0, v_a_4403_);
lean_closure_set(v___f_4409_, 1, v___x_4408_);
v___x_4410_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_4380_, v_a_4381_);
if (lean_obj_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; lean_object* v___f_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v___x_4410_, 1);
v___f_4412_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___lam__1___boxed), 15, 1);
lean_closure_set(v___f_4412_, 0, v_a_4411_);
v___x_4413_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__0));
v___x_4414_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedBounds_default___closed__2);
v___x_4415_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__1));
v___x_4416_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__2));
v___x_4417_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__3));
v___x_4418_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg___closed__1);
v___x_4419_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___closed__4);
v___x_4420_ = lean_st_mk_ref(v___x_4419_);
v___x_4421_ = lean_st_mk_ref(v___x_4418_);
lean_inc_ref(v_e_4380_);
v___x_4422_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v___x_4413_, v___x_4414_, v___f_4409_, v___f_4412_, v___x_4415_, v___x_4416_, v_e_4380_, v___x_4417_, v___x_4421_, v___x_4420_, v_a_4381_, v_a_4382_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v_a_4387_, v_a_4388_, v_a_4389_, v_a_4390_);
if (lean_obj_tag(v___x_4422_) == 0)
{
lean_object* v_a_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; 
v_a_4423_ = lean_ctor_get(v___x_4422_, 0);
lean_inc(v_a_4423_);
lean_dec_ref_known(v___x_4422_, 1);
v___x_4424_ = lean_st_ref_get(v___x_4421_);
lean_dec(v___x_4421_);
lean_dec(v___x_4424_);
v___x_4425_ = lean_st_ref_get(v___x_4420_);
lean_dec(v___x_4420_);
lean_dec(v___x_4425_);
v___x_4426_ = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_4381_, v_a_4389_);
if (lean_obj_tag(v___x_4426_) == 0)
{
lean_object* v_a_4427_; lean_object* v___x_4429_; uint8_t v_isShared_4430_; uint8_t v_isSharedCheck_4461_; 
v_a_4427_ = lean_ctor_get(v___x_4426_, 0);
v_isSharedCheck_4461_ = !lean_is_exclusive(v___x_4426_);
if (v_isSharedCheck_4461_ == 0)
{
v___x_4429_ = v___x_4426_;
v_isShared_4430_ = v_isSharedCheck_4461_;
goto v_resetjp_4428_;
}
else
{
lean_inc(v_a_4427_);
lean_dec(v___x_4426_);
v___x_4429_ = lean_box(0);
v_isShared_4430_ = v_isSharedCheck_4461_;
goto v_resetjp_4428_;
}
v_resetjp_4428_:
{
uint8_t v___x_4431_; 
v___x_4431_ = lean_unbox(v_a_4427_);
lean_dec(v_a_4427_);
if (v___x_4431_ == 0)
{
lean_object* v_root_4432_; lean_object* v_ordered_4433_; lean_object* v___x_4434_; lean_object* v_a_4436_; lean_object* v___x_4445_; lean_object* v___x_4446_; 
v_root_4432_ = lean_ctor_get(v_a_4423_, 0);
v_ordered_4433_ = lean_ctor_get(v_root_4432_, 0);
lean_inc(v_ordered_4433_);
v___x_4434_ = lean_box(0);
v___x_4445_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1___closed__0));
v___x_4446_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__1(v_a_4423_, v_e_4380_, v___x_4445_, v_ordered_4433_, v_a_4381_, v_a_4382_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v_a_4387_, v_a_4388_, v_a_4389_, v_a_4390_);
if (lean_obj_tag(v___x_4446_) == 0)
{
lean_object* v_a_4447_; lean_object* v_a_4448_; 
v_a_4447_ = lean_ctor_get(v___x_4446_, 0);
lean_inc(v_a_4447_);
lean_dec_ref_known(v___x_4446_, 1);
v_a_4448_ = lean_ctor_get(v_a_4447_, 0);
lean_inc(v_a_4448_);
lean_dec(v_a_4447_);
v_a_4436_ = v_a_4448_;
goto v___jp_4435_;
}
else
{
lean_object* v_a_4449_; lean_object* v___x_4451_; uint8_t v_isShared_4452_; uint8_t v_isSharedCheck_4456_; 
lean_del_object(v___x_4429_);
v_a_4449_ = lean_ctor_get(v___x_4446_, 0);
v_isSharedCheck_4456_ = !lean_is_exclusive(v___x_4446_);
if (v_isSharedCheck_4456_ == 0)
{
v___x_4451_ = v___x_4446_;
v_isShared_4452_ = v_isSharedCheck_4456_;
goto v_resetjp_4450_;
}
else
{
lean_inc(v_a_4449_);
lean_dec(v___x_4446_);
v___x_4451_ = lean_box(0);
v_isShared_4452_ = v_isSharedCheck_4456_;
goto v_resetjp_4450_;
}
v_resetjp_4450_:
{
lean_object* v___x_4454_; 
if (v_isShared_4452_ == 0)
{
v___x_4454_ = v___x_4451_;
goto v_reusejp_4453_;
}
else
{
lean_object* v_reuseFailAlloc_4455_; 
v_reuseFailAlloc_4455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4455_, 0, v_a_4449_);
v___x_4454_ = v_reuseFailAlloc_4455_;
goto v_reusejp_4453_;
}
v_reusejp_4453_:
{
return v___x_4454_;
}
}
}
v___jp_4435_:
{
lean_object* v_fst_4437_; 
v_fst_4437_ = lean_ctor_get(v_a_4436_, 0);
lean_inc(v_fst_4437_);
lean_dec_ref(v_a_4436_);
if (lean_obj_tag(v_fst_4437_) == 0)
{
lean_object* v___x_4439_; 
if (v_isShared_4430_ == 0)
{
lean_ctor_set(v___x_4429_, 0, v___x_4434_);
v___x_4439_ = v___x_4429_;
goto v_reusejp_4438_;
}
else
{
lean_object* v_reuseFailAlloc_4440_; 
v_reuseFailAlloc_4440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4440_, 0, v___x_4434_);
v___x_4439_ = v_reuseFailAlloc_4440_;
goto v_reusejp_4438_;
}
v_reusejp_4438_:
{
return v___x_4439_;
}
}
else
{
lean_object* v_val_4441_; lean_object* v___x_4443_; 
v_val_4441_ = lean_ctor_get(v_fst_4437_, 0);
lean_inc(v_val_4441_);
lean_dec_ref_known(v_fst_4437_, 1);
if (v_isShared_4430_ == 0)
{
lean_ctor_set(v___x_4429_, 0, v_val_4441_);
v___x_4443_ = v___x_4429_;
goto v_reusejp_4442_;
}
else
{
lean_object* v_reuseFailAlloc_4444_; 
v_reuseFailAlloc_4444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4444_, 0, v_val_4441_);
v___x_4443_ = v_reuseFailAlloc_4444_;
goto v_reusejp_4442_;
}
v_reusejp_4442_:
{
return v___x_4443_;
}
}
}
}
else
{
lean_object* v___x_4457_; lean_object* v___x_4459_; 
lean_dec(v_a_4423_);
lean_dec_ref(v_e_4380_);
v___x_4457_ = lean_box(0);
if (v_isShared_4430_ == 0)
{
lean_ctor_set(v___x_4429_, 0, v___x_4457_);
v___x_4459_ = v___x_4429_;
goto v_reusejp_4458_;
}
else
{
lean_object* v_reuseFailAlloc_4460_; 
v_reuseFailAlloc_4460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4460_, 0, v___x_4457_);
v___x_4459_ = v_reuseFailAlloc_4460_;
goto v_reusejp_4458_;
}
v_reusejp_4458_:
{
return v___x_4459_;
}
}
}
}
else
{
lean_object* v_a_4462_; lean_object* v___x_4464_; uint8_t v_isShared_4465_; uint8_t v_isSharedCheck_4469_; 
lean_dec(v_a_4423_);
lean_dec_ref(v_e_4380_);
v_a_4462_ = lean_ctor_get(v___x_4426_, 0);
v_isSharedCheck_4469_ = !lean_is_exclusive(v___x_4426_);
if (v_isSharedCheck_4469_ == 0)
{
v___x_4464_ = v___x_4426_;
v_isShared_4465_ = v_isSharedCheck_4469_;
goto v_resetjp_4463_;
}
else
{
lean_inc(v_a_4462_);
lean_dec(v___x_4426_);
v___x_4464_ = lean_box(0);
v_isShared_4465_ = v_isSharedCheck_4469_;
goto v_resetjp_4463_;
}
v_resetjp_4463_:
{
lean_object* v___x_4467_; 
if (v_isShared_4465_ == 0)
{
v___x_4467_ = v___x_4464_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4468_; 
v_reuseFailAlloc_4468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4468_, 0, v_a_4462_);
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
lean_dec(v___x_4421_);
lean_dec(v___x_4420_);
lean_dec_ref(v_e_4380_);
v_a_4470_ = lean_ctor_get(v___x_4422_, 0);
v_isSharedCheck_4477_ = !lean_is_exclusive(v___x_4422_);
if (v_isSharedCheck_4477_ == 0)
{
v___x_4472_ = v___x_4422_;
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
else
{
lean_inc(v_a_4470_);
lean_dec(v___x_4422_);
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
lean_dec_ref(v___f_4409_);
lean_dec_ref(v_e_4380_);
v_a_4478_ = lean_ctor_get(v___x_4410_, 0);
v_isSharedCheck_4485_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4485_ == 0)
{
v___x_4480_ = v___x_4410_;
v_isShared_4481_ = v_isSharedCheck_4485_;
goto v_resetjp_4479_;
}
else
{
lean_inc(v_a_4478_);
lean_dec(v___x_4410_);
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
lean_object* v___x_4486_; lean_object* v___x_4488_; 
lean_dec(v_a_4403_);
lean_dec_ref(v_e_4380_);
v___x_4486_ = lean_box(0);
if (v_isShared_4406_ == 0)
{
lean_ctor_set(v___x_4405_, 0, v___x_4486_);
v___x_4488_ = v___x_4405_;
goto v_reusejp_4487_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v___x_4486_);
v___x_4488_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4487_;
}
v_reusejp_4487_:
{
return v___x_4488_;
}
}
}
}
else
{
lean_object* v_a_4491_; lean_object* v___x_4493_; uint8_t v_isShared_4494_; uint8_t v_isSharedCheck_4498_; 
lean_dec_ref(v_e_4380_);
v_a_4491_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4498_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4498_ == 0)
{
v___x_4493_ = v___x_4402_;
v_isShared_4494_ = v_isSharedCheck_4498_;
goto v_resetjp_4492_;
}
else
{
lean_inc(v_a_4491_);
lean_dec(v___x_4402_);
v___x_4493_ = lean_box(0);
v_isShared_4494_ = v_isSharedCheck_4498_;
goto v_resetjp_4492_;
}
v_resetjp_4492_:
{
lean_object* v___x_4496_; 
if (v_isShared_4494_ == 0)
{
v___x_4496_ = v___x_4493_;
goto v_reusejp_4495_;
}
else
{
lean_object* v_reuseFailAlloc_4497_; 
v_reuseFailAlloc_4497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4497_, 0, v_a_4491_);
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
}
}
else
{
lean_object* v_a_4500_; lean_object* v___x_4502_; uint8_t v_isShared_4503_; uint8_t v_isSharedCheck_4507_; 
lean_dec_ref(v_e_4380_);
v_a_4500_ = lean_ctor_get(v___x_4392_, 0);
v_isSharedCheck_4507_ = !lean_is_exclusive(v___x_4392_);
if (v_isSharedCheck_4507_ == 0)
{
v___x_4502_ = v___x_4392_;
v_isShared_4503_ = v_isSharedCheck_4507_;
goto v_resetjp_4501_;
}
else
{
lean_inc(v_a_4500_);
lean_dec(v___x_4392_);
v___x_4502_ = lean_box(0);
v_isShared_4503_ = v_isSharedCheck_4507_;
goto v_resetjp_4501_;
}
v_resetjp_4501_:
{
lean_object* v___x_4505_; 
if (v_isShared_4503_ == 0)
{
v___x_4505_ = v___x_4502_;
goto v_reusejp_4504_;
}
else
{
lean_object* v_reuseFailAlloc_4506_; 
v_reuseFailAlloc_4506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4506_, 0, v_a_4500_);
v___x_4505_ = v_reuseFailAlloc_4506_;
goto v_reusejp_4504_;
}
v_reusejp_4504_:
{
return v___x_4505_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull___boxed(lean_object* v_e_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_, lean_object* v_a_4513_, lean_object* v_a_4514_, lean_object* v_a_4515_, lean_object* v_a_4516_, lean_object* v_a_4517_, lean_object* v_a_4518_, lean_object* v_a_4519_){
_start:
{
lean_object* v_res_4520_; 
v_res_4520_ = l_Lean_Meta_Grind_Arith_Cutsat_assertOrHull(v_e_4508_, v_a_4509_, v_a_4510_, v_a_4511_, v_a_4512_, v_a_4513_, v_a_4514_, v_a_4515_, v_a_4516_, v_a_4517_, v_a_4518_);
lean_dec(v_a_4518_);
lean_dec_ref(v_a_4517_);
lean_dec(v_a_4516_);
lean_dec_ref(v_a_4515_);
lean_dec(v_a_4514_);
lean_dec_ref(v_a_4513_);
lean_dec(v_a_4512_);
lean_dec_ref(v_a_4511_);
lean_dec(v_a_4510_);
lean_dec(v_a_4509_);
return v_res_4520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(lean_object* v_00_u03c3_4521_, lean_object* v_x_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_){
_start:
{
lean_object* v___x_4536_; 
v___x_4536_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___redArg(v_x_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_);
return v___x_4536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3___boxed(lean_object* v_00_u03c3_4537_, lean_object* v_x_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_){
_start:
{
lean_object* v_res_4552_; 
v_res_4552_ = l___private_Lean_Meta_Tactic_Grind_Formula_0__Lean_Meta_Grind_Formula_runFold___at___00Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0_spec__3(v_00_u03c3_4537_, v_x_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_, v___y_4546_, v___y_4547_, v___y_4548_, v___y_4549_, v___y_4550_);
lean_dec(v___y_4550_);
lean_dec_ref(v___y_4549_);
lean_dec(v___y_4548_);
lean_dec_ref(v___y_4547_);
lean_dec(v___y_4546_);
lean_dec_ref(v___y_4545_);
lean_dec(v___y_4544_);
lean_dec_ref(v___y_4543_);
lean_dec(v___y_4542_);
lean_dec(v___y_4541_);
lean_dec(v___y_4540_);
lean_dec(v___y_4539_);
return v_res_4552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(lean_object* v_00_u03c3_4553_, lean_object* v_canContribute_4554_, lean_object* v_empty_4555_, lean_object* v_isEmpty_4556_, lean_object* v_atom_4557_, lean_object* v_and_4558_, lean_object* v_or_4559_, lean_object* v_e_4560_, lean_object* v_admitConjunct_4561_, lean_object* v___y_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_){
_start:
{
lean_object* v___x_4575_; 
v___x_4575_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___redArg(v_canContribute_4554_, v_empty_4555_, v_isEmpty_4556_, v_atom_4557_, v_and_4558_, v_or_4559_, v_e_4560_, v_admitConjunct_4561_, v___y_4562_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_);
return v___x_4575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_4576_ = _args[0];
lean_object* v_canContribute_4577_ = _args[1];
lean_object* v_empty_4578_ = _args[2];
lean_object* v_isEmpty_4579_ = _args[3];
lean_object* v_atom_4580_ = _args[4];
lean_object* v_and_4581_ = _args[5];
lean_object* v_or_4582_ = _args[6];
lean_object* v_e_4583_ = _args[7];
lean_object* v_admitConjunct_4584_ = _args[8];
lean_object* v___y_4585_ = _args[9];
lean_object* v___y_4586_ = _args[10];
lean_object* v___y_4587_ = _args[11];
lean_object* v___y_4588_ = _args[12];
lean_object* v___y_4589_ = _args[13];
lean_object* v___y_4590_ = _args[14];
lean_object* v___y_4591_ = _args[15];
lean_object* v___y_4592_ = _args[16];
lean_object* v___y_4593_ = _args[17];
lean_object* v___y_4594_ = _args[18];
lean_object* v___y_4595_ = _args[19];
lean_object* v___y_4596_ = _args[20];
lean_object* v___y_4597_ = _args[21];
_start:
{
lean_object* v_res_4598_; 
v_res_4598_ = l_Lean_Meta_Grind_Formula_foldRelevantM___at___00Lean_Meta_Grind_Arith_Cutsat_assertOrHull_spec__0(v_00_u03c3_4576_, v_canContribute_4577_, v_empty_4578_, v_isEmpty_4579_, v_atom_4580_, v_and_4581_, v_or_4582_, v_e_4583_, v_admitConjunct_4584_, v___y_4585_, v___y_4586_, v___y_4587_, v___y_4588_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_);
lean_dec(v___y_4596_);
lean_dec_ref(v___y_4595_);
lean_dec(v___y_4594_);
lean_dec_ref(v___y_4593_);
lean_dec(v___y_4592_);
lean_dec_ref(v___y_4591_);
lean_dec(v___y_4590_);
lean_dec_ref(v___y_4589_);
lean_dec(v___y_4588_);
lean_dec(v___y_4587_);
lean_dec(v___y_4586_);
lean_dec(v___y_4585_);
return v_res_4598_;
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
