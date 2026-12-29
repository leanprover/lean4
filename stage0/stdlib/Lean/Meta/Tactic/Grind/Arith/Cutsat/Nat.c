// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util import Init.Data.Int.OfNat import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.NatInstTesters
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHDivInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHModInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHPowInt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntMul(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntAdd(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHAddNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHMulNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntDiv(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHDivNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntMod(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHModNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIntPowNat(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHPowNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getNatValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_mkIntNatCast(lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHMulNat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHDivNat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHModNat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstHPowNat___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__0_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ToInt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "natCast_ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(238, 161, 137, 195, 161, 239, 200, 79)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "add_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 126, 174, 185, 27, 56, 123, 61)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "mod_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 250, 102, 19, 8, 50, 252, 167)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "div_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 168, 146, 132, 240, 126, 147, 62)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "pow_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__0_value),LEAN_SCALAR_PTR_LITERAL(252, 58, 93, 228, 192, 253, 115, 4)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "mul_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(4, 173, 245, 176, 99, 227, 18, 222)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 119, 195, 92, 68, 86, 209, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__4_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__6_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__7_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__9_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__10_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__12_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__13_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__15_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__16_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(165, 91, 87, 132, 175, 103, 206, 109)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "isLt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(222, 150, 50, 101, 25, 222, 136, 68)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1_spec__2(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNatCastInt"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 224, 75, 57, 255, 108, 159, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 96, .m_capacity = 96, .m_length = 95, .m_data = "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat.0.Lean.Meta.Grind.Arith.Cutsat.mkNonnegThm\?.go"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Nonneg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__1_value),LEAN_SCALAR_PTR_LITERAL(221, 113, 7, 185, 57, 18, 171, 207)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__8_value),LEAN_SCALAR_PTR_LITERAL(18, 216, 199, 74, 39, 140, 254, 20)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__11_value),LEAN_SCALAR_PTR_LITERAL(188, 150, 118, 217, 197, 2, 106, 60)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "div"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__14_value),LEAN_SCALAR_PTR_LITERAL(3, 105, 42, 253, 30, 168, 164, 158)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mod"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__17_value),LEAN_SCALAR_PTR_LITERAL(52, 118, 58, 105, 21, 29, 158, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pow"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__20_value),LEAN_SCALAR_PTR_LITERAL(91, 38, 36, 71, 236, 90, 216, 150)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__23_value),LEAN_SCALAR_PTR_LITERAL(195, 74, 119, 167, 0, 49, 135, 237)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toPoly"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 134, 248, 74, 100, 20, 67, 14)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__3(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_6_ = lean_unsigned_to_nat(1u);
v___x_7_ = l_Lean_Level_ofNat(v___x_6_);
return v___x_7_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_8_ = lean_box(0);
v___x_9_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__3);
v___x_10_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_8_);
return v___x_10_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__5(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4);
v___x_12_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__2));
v___x_13_ = l_Lean_mkConst(v___x_12_, v___x_11_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl(lean_object* v_e_14_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_15_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__5);
v___x_16_ = l_Lean_Int_mkType;
lean_inc_ref(v_e_14_);
v___x_17_ = l_Lean_mkAppB(v___x_15_, v___x_16_, v_e_14_);
v___x_18_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_18_, 0, v_e_14_);
lean_ctor_set(v___x_18_, 1, v___x_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_19_, lean_object* v_x_20_, lean_object* v_x_21_, lean_object* v_x_22_){
_start:
{
lean_object* v_ks_23_; lean_object* v_vs_24_; lean_object* v___x_26_; uint8_t v_isShared_27_; uint8_t v_isSharedCheck_50_; 
v_ks_23_ = lean_ctor_get(v_x_19_, 0);
v_vs_24_ = lean_ctor_get(v_x_19_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_x_19_);
if (v_isSharedCheck_50_ == 0)
{
v___x_26_ = v_x_19_;
v_isShared_27_ = v_isSharedCheck_50_;
goto v_resetjp_25_;
}
else
{
lean_inc(v_vs_24_);
lean_inc(v_ks_23_);
lean_dec(v_x_19_);
v___x_26_ = lean_box(0);
v_isShared_27_ = v_isSharedCheck_50_;
goto v_resetjp_25_;
}
v_resetjp_25_:
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_array_get_size(v_ks_23_);
v___x_29_ = lean_nat_dec_lt(v_x_20_, v___x_28_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_33_; 
lean_dec(v_x_20_);
v___x_30_ = lean_array_push(v_ks_23_, v_x_21_);
v___x_31_ = lean_array_push(v_vs_24_, v_x_22_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 1, v___x_31_);
lean_ctor_set(v___x_26_, 0, v___x_30_);
v___x_33_ = v___x_26_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v___x_30_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v___x_31_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
return v___x_33_;
}
}
else
{
lean_object* v_k_x27_35_; size_t v___x_36_; size_t v___x_37_; uint8_t v___x_38_; 
v_k_x27_35_ = lean_array_fget_borrowed(v_ks_23_, v_x_20_);
v___x_36_ = lean_ptr_addr(v_x_21_);
v___x_37_ = lean_ptr_addr(v_k_x27_35_);
v___x_38_ = lean_usize_dec_eq(v___x_36_, v___x_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_40_; 
if (v_isShared_27_ == 0)
{
v___x_40_ = v___x_26_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_ks_23_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_vs_24_);
v___x_40_ = v_reuseFailAlloc_44_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(1u);
v___x_42_ = lean_nat_add(v_x_20_, v___x_41_);
lean_dec(v_x_20_);
v_x_19_ = v___x_40_;
v_x_20_ = v___x_42_;
goto _start;
}
}
else
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_45_ = lean_array_fset(v_ks_23_, v_x_20_, v_x_21_);
v___x_46_ = lean_array_fset(v_vs_24_, v_x_20_, v_x_22_);
lean_dec(v_x_20_);
if (v_isShared_27_ == 0)
{
lean_ctor_set(v___x_26_, 1, v___x_46_);
lean_ctor_set(v___x_26_, 0, v___x_45_);
v___x_48_ = v___x_26_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v___x_45_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v___x_46_);
v___x_48_ = v_reuseFailAlloc_49_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
return v___x_48_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4___redArg(lean_object* v_n_51_, lean_object* v_k_52_, lean_object* v_v_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5___redArg(v_n_51_, v___x_54_, v_k_52_, v_v_53_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(lean_object* v_x_57_, size_t v_x_58_, size_t v_x_59_, lean_object* v_x_60_, lean_object* v_x_61_){
_start:
{
if (lean_ptr_tag(v_x_57_) == 0)
{
lean_object* v_es_62_; size_t v___x_63_; size_t v___x_64_; lean_object* v_j_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v_es_62_ = lean_ctor_get(v_x_57_, 0);
v___x_63_ = ((size_t)31ULL);
v___x_64_ = lean_usize_land(v_x_58_, v___x_63_);
v_j_65_ = lean_usize_to_nat(v___x_64_);
v___x_66_ = lean_array_get_size(v_es_62_);
v___x_67_ = lean_nat_dec_lt(v_j_65_, v___x_66_);
if (v___x_67_ == 0)
{
lean_dec(v_j_65_);
lean_dec(v_x_61_);
lean_dec_ref(v_x_60_);
return v_x_57_;
}
else
{
lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_109_; 
lean_inc_ref(v_es_62_);
v_isSharedCheck_109_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_109_ == 0)
{
lean_object* v_unused_110_; 
v_unused_110_ = lean_ctor_get(v_x_57_, 0);
lean_dec(v_unused_110_);
v___x_69_ = v_x_57_;
v_isShared_70_ = v_isSharedCheck_109_;
goto v_resetjp_68_;
}
else
{
lean_dec(v_x_57_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_109_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v_xs_71_; lean_object* v_v_72_; lean_object* v___x_73_; lean_object* v_xs_x27_74_; lean_object* v___y_76_; 
v_xs_71_ = lean_ensure_exclusive_array(v_es_62_);
v_v_72_ = lean_array_fget_borrowed(v_xs_71_, v_j_65_);
v___x_73_ = lean_box(0);
v_xs_x27_74_ = lean_array_fset_exclusive_no_dec(v_xs_71_, v_j_65_, v___x_73_);
switch(lean_obj_tag(v_v_72_))
{
case 0:
{
lean_object* v_key_81_; lean_object* v_val_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_94_; 
v_key_81_ = lean_ctor_get(v_v_72_, 0);
v_val_82_ = lean_ctor_get(v_v_72_, 1);
v_isSharedCheck_94_ = !lean_is_exclusive(v_v_72_);
if (v_isSharedCheck_94_ == 0)
{
v___x_84_ = v_v_72_;
v_isShared_85_ = v_isSharedCheck_94_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_val_82_);
lean_inc(v_key_81_);
lean_dec(v_v_72_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_94_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
size_t v___x_86_; size_t v___x_87_; uint8_t v___x_88_; 
v___x_86_ = lean_ptr_addr(v_x_60_);
v___x_87_ = lean_ptr_addr(v_key_81_);
v___x_88_ = lean_usize_dec_eq(v___x_86_, v___x_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; lean_object* v___x_90_; 
lean_del_object(v___x_84_);
v___x_89_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_81_, v_val_82_, v_x_60_, v_x_61_);
v___x_90_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
v___y_76_ = v___x_90_;
goto v___jp_75_;
}
else
{
lean_object* v___x_92_; 
lean_dec(v_val_82_);
lean_dec(v_key_81_);
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 1, v_x_61_);
lean_ctor_set(v___x_84_, 0, v_x_60_);
v___x_92_ = v___x_84_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_x_60_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_x_61_);
v___x_92_ = v_reuseFailAlloc_93_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
v___y_76_ = v___x_92_;
goto v___jp_75_;
}
}
}
}
case 1:
{
lean_object* v_node_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_107_; 
v_node_95_ = lean_ctor_get(v_v_72_, 0);
v_isSharedCheck_107_ = !lean_is_exclusive(v_v_72_);
if (v_isSharedCheck_107_ == 0)
{
v___x_97_ = v_v_72_;
v_isShared_98_ = v_isSharedCheck_107_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_node_95_);
lean_dec(v_v_72_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_107_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
size_t v___x_99_; size_t v___x_100_; size_t v___x_101_; size_t v___x_102_; lean_object* v___x_103_; lean_object* v___x_105_; 
v___x_99_ = ((size_t)5ULL);
v___x_100_ = lean_usize_shift_right(v_x_58_, v___x_99_);
v___x_101_ = ((size_t)1ULL);
v___x_102_ = lean_usize_add(v_x_59_, v___x_101_);
v___x_103_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(v_node_95_, v___x_100_, v___x_102_, v_x_60_, v_x_61_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 0, v___x_103_);
v___x_105_ = v___x_97_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_103_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
v___y_76_ = v___x_105_;
goto v___jp_75_;
}
}
}
case 2:
{
lean_object* v___x_108_; 
v___x_108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_108_, 0, v_x_60_);
lean_ctor_set(v___x_108_, 1, v_x_61_);
v___y_76_ = v___x_108_;
goto v___jp_75_;
}
default: LEAN_UNREACHABLE();
}
v___jp_75_:
{
lean_object* v___x_77_; lean_object* v___x_79_; 
v___x_77_ = lean_array_fset(v_xs_x27_74_, v_j_65_, v___y_76_);
lean_dec(v_j_65_);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 0, v___x_77_);
v___x_79_ = v___x_69_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_77_);
v___x_79_ = v_reuseFailAlloc_80_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
return v___x_79_;
}
}
}
}
}
else
{
lean_object* v_ks_111_; lean_object* v_vs_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_130_; 
v_ks_111_ = lean_ctor_get(v_x_57_, 0);
v_vs_112_ = lean_ctor_get(v_x_57_, 1);
v_isSharedCheck_130_ = !lean_is_exclusive(v_x_57_);
if (v_isSharedCheck_130_ == 0)
{
v___x_114_ = v_x_57_;
v_isShared_115_ = v_isSharedCheck_130_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_vs_112_);
lean_inc(v_ks_111_);
lean_dec(v_x_57_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_130_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_117_; 
if (v_isShared_115_ == 0)
{
v___x_117_ = v___x_114_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_ks_111_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_vs_112_);
v___x_117_ = v_reuseFailAlloc_129_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
lean_object* v_newNode_118_; size_t v___x_119_; uint8_t v___x_120_; 
v_newNode_118_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4___redArg(v___x_117_, v_x_60_, v_x_61_);
v___x_119_ = ((size_t)7ULL);
v___x_120_ = lean_usize_dec_le(v___x_119_, v_x_59_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_121_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_118_);
v___x_122_ = lean_unsigned_to_nat(4u);
v___x_123_ = lean_nat_dec_lt(v___x_121_, v___x_122_);
lean_dec(v___x_121_);
if (v___x_123_ == 0)
{
lean_object* v_ks_124_; lean_object* v_vs_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v_ks_124_ = lean_ctor_get(v_newNode_118_, 0);
lean_inc_ref(v_ks_124_);
v_vs_125_ = lean_ctor_get(v_newNode_118_, 1);
lean_inc_ref(v_vs_125_);
lean_dec_ref(v_newNode_118_);
v___x_126_ = lean_unsigned_to_nat(0u);
v___x_127_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___closed__0);
v___x_128_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg(v_x_59_, v_ks_124_, v_vs_125_, v___x_126_, v___x_127_);
lean_dec_ref(v_vs_125_);
lean_dec_ref(v_ks_124_);
return v___x_128_;
}
else
{
return v_newNode_118_;
}
}
else
{
return v_newNode_118_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg(size_t v_depth_131_, lean_object* v_keys_132_, lean_object* v_vals_133_, lean_object* v_i_134_, lean_object* v_entries_135_){
_start:
{
lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_136_ = lean_array_get_size(v_keys_132_);
v___x_137_ = lean_nat_dec_lt(v_i_134_, v___x_136_);
if (v___x_137_ == 0)
{
lean_dec(v_i_134_);
return v_entries_135_;
}
else
{
lean_object* v_k_138_; lean_object* v_v_139_; size_t v___x_140_; size_t v___x_141_; size_t v___x_142_; uint64_t v___x_143_; size_t v_h_144_; size_t v___x_145_; lean_object* v___x_146_; size_t v___x_147_; size_t v___x_148_; size_t v___x_149_; size_t v_h_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v_k_138_ = lean_array_fget_borrowed(v_keys_132_, v_i_134_);
v_v_139_ = lean_array_fget_borrowed(v_vals_133_, v_i_134_);
v___x_140_ = lean_ptr_addr(v_k_138_);
v___x_141_ = ((size_t)3ULL);
v___x_142_ = lean_usize_shift_right(v___x_140_, v___x_141_);
v___x_143_ = lean_usize_to_uint64(v___x_142_);
v_h_144_ = lean_uint64_to_usize(v___x_143_);
v___x_145_ = ((size_t)5ULL);
v___x_146_ = lean_unsigned_to_nat(1u);
v___x_147_ = ((size_t)1ULL);
v___x_148_ = lean_usize_sub(v_depth_131_, v___x_147_);
v___x_149_ = lean_usize_mul(v___x_145_, v___x_148_);
v_h_150_ = lean_usize_shift_right(v_h_144_, v___x_149_);
v___x_151_ = lean_nat_add(v_i_134_, v___x_146_);
lean_dec(v_i_134_);
lean_inc(v_v_139_);
lean_inc(v_k_138_);
v___x_152_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(v_entries_135_, v_h_150_, v_depth_131_, v_k_138_, v_v_139_);
v_i_134_ = v___x_151_;
v_entries_135_ = v___x_152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_154_, lean_object* v_keys_155_, lean_object* v_vals_156_, lean_object* v_i_157_, lean_object* v_entries_158_){
_start:
{
size_t v_depth_boxed_159_; lean_object* v_res_160_; 
v_depth_boxed_159_ = lean_unbox_usize(v_depth_154_);
lean_dec(v_depth_154_);
v_res_160_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg(v_depth_boxed_159_, v_keys_155_, v_vals_156_, v_i_157_, v_entries_158_);
lean_dec_ref(v_vals_156_);
lean_dec_ref(v_keys_155_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg___boxed(lean_object* v_x_161_, lean_object* v_x_162_, lean_object* v_x_163_, lean_object* v_x_164_, lean_object* v_x_165_){
_start:
{
size_t v_x_7478__boxed_166_; size_t v_x_7479__boxed_167_; lean_object* v_res_168_; 
v_x_7478__boxed_166_ = lean_unbox_usize(v_x_162_);
lean_dec(v_x_162_);
v_x_7479__boxed_167_ = lean_unbox_usize(v_x_163_);
lean_dec(v_x_163_);
v_res_168_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(v_x_161_, v_x_7478__boxed_166_, v_x_7479__boxed_167_, v_x_164_, v_x_165_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1___redArg(lean_object* v_x_169_, lean_object* v_x_170_, lean_object* v_x_171_){
_start:
{
size_t v___x_172_; size_t v___x_173_; size_t v___x_174_; uint64_t v___x_175_; size_t v___x_176_; size_t v___x_177_; lean_object* v___x_178_; 
v___x_172_ = lean_ptr_addr(v_x_170_);
v___x_173_ = ((size_t)3ULL);
v___x_174_ = lean_usize_shift_right(v___x_172_, v___x_173_);
v___x_175_ = lean_usize_to_uint64(v___x_174_);
v___x_176_ = lean_uint64_to_usize(v___x_175_);
v___x_177_ = ((size_t)1ULL);
v___x_178_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(v_x_169_, v___x_176_, v___x_177_, v_x_170_, v_x_171_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___lam__0(lean_object* v_e_179_, lean_object* v___x_180_, lean_object* v_s_181_){
_start:
{
lean_object* v_vars_182_; lean_object* v_varMap_183_; lean_object* v_varsHistory_184_; lean_object* v_natToIntMap_185_; lean_object* v_natDef_186_; lean_object* v_dvds_187_; lean_object* v_lowers_188_; lean_object* v_uppers_189_; lean_object* v_diseqs_190_; lean_object* v_elimEqs_191_; lean_object* v_active_192_; lean_object* v_elimStack_193_; lean_object* v_occurs_194_; lean_object* v_assignment_195_; lean_object* v_nextCnstrId_196_; uint8_t v_caseSplits_197_; lean_object* v_steps_198_; lean_object* v_penalties_199_; lean_object* v_numReorderRequests_200_; lean_object* v_conflict_x3f_201_; lean_object* v_diseqSplits_202_; lean_object* v_divMod_203_; uint8_t v_usedCommRing_204_; lean_object* v_nonlinearOccs_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_213_; 
v_vars_182_ = lean_ctor_get(v_s_181_, 0);
v_varMap_183_ = lean_ctor_get(v_s_181_, 1);
v_varsHistory_184_ = lean_ctor_get(v_s_181_, 2);
v_natToIntMap_185_ = lean_ctor_get(v_s_181_, 3);
v_natDef_186_ = lean_ctor_get(v_s_181_, 4);
v_dvds_187_ = lean_ctor_get(v_s_181_, 5);
v_lowers_188_ = lean_ctor_get(v_s_181_, 6);
v_uppers_189_ = lean_ctor_get(v_s_181_, 7);
v_diseqs_190_ = lean_ctor_get(v_s_181_, 8);
v_elimEqs_191_ = lean_ctor_get(v_s_181_, 9);
v_active_192_ = lean_ctor_get(v_s_181_, 10);
v_elimStack_193_ = lean_ctor_get(v_s_181_, 11);
v_occurs_194_ = lean_ctor_get(v_s_181_, 12);
v_assignment_195_ = lean_ctor_get(v_s_181_, 13);
v_nextCnstrId_196_ = lean_ctor_get(v_s_181_, 14);
v_caseSplits_197_ = lean_ctor_get_uint8(v_s_181_, sizeof(void*)*22);
v_steps_198_ = lean_ctor_get(v_s_181_, 15);
v_penalties_199_ = lean_ctor_get(v_s_181_, 16);
v_numReorderRequests_200_ = lean_ctor_get(v_s_181_, 17);
v_conflict_x3f_201_ = lean_ctor_get(v_s_181_, 18);
v_diseqSplits_202_ = lean_ctor_get(v_s_181_, 19);
v_divMod_203_ = lean_ctor_get(v_s_181_, 20);
v_usedCommRing_204_ = lean_ctor_get_uint8(v_s_181_, sizeof(void*)*22 + 1);
v_nonlinearOccs_205_ = lean_ctor_get(v_s_181_, 21);
v_isSharedCheck_213_ = !lean_is_exclusive(v_s_181_);
if (v_isSharedCheck_213_ == 0)
{
v___x_207_ = v_s_181_;
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_nonlinearOccs_205_);
lean_inc(v_divMod_203_);
lean_inc(v_diseqSplits_202_);
lean_inc(v_conflict_x3f_201_);
lean_inc(v_numReorderRequests_200_);
lean_inc(v_penalties_199_);
lean_inc(v_steps_198_);
lean_inc(v_nextCnstrId_196_);
lean_inc(v_assignment_195_);
lean_inc(v_occurs_194_);
lean_inc(v_elimStack_193_);
lean_inc(v_active_192_);
lean_inc(v_elimEqs_191_);
lean_inc(v_diseqs_190_);
lean_inc(v_uppers_189_);
lean_inc(v_lowers_188_);
lean_inc(v_dvds_187_);
lean_inc(v_natDef_186_);
lean_inc(v_natToIntMap_185_);
lean_inc(v_varsHistory_184_);
lean_inc(v_varMap_183_);
lean_inc(v_vars_182_);
lean_dec(v_s_181_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_209_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1___redArg(v_natToIntMap_185_, v_e_179_, v___x_180_);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 3, v___x_209_);
v___x_211_ = v___x_207_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_vars_182_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v_varMap_183_);
lean_ctor_set(v_reuseFailAlloc_212_, 2, v_varsHistory_184_);
lean_ctor_set(v_reuseFailAlloc_212_, 3, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_212_, 4, v_natDef_186_);
lean_ctor_set(v_reuseFailAlloc_212_, 5, v_dvds_187_);
lean_ctor_set(v_reuseFailAlloc_212_, 6, v_lowers_188_);
lean_ctor_set(v_reuseFailAlloc_212_, 7, v_uppers_189_);
lean_ctor_set(v_reuseFailAlloc_212_, 8, v_diseqs_190_);
lean_ctor_set(v_reuseFailAlloc_212_, 9, v_elimEqs_191_);
lean_ctor_set(v_reuseFailAlloc_212_, 10, v_active_192_);
lean_ctor_set(v_reuseFailAlloc_212_, 11, v_elimStack_193_);
lean_ctor_set(v_reuseFailAlloc_212_, 12, v_occurs_194_);
lean_ctor_set(v_reuseFailAlloc_212_, 13, v_assignment_195_);
lean_ctor_set(v_reuseFailAlloc_212_, 14, v_nextCnstrId_196_);
lean_ctor_set(v_reuseFailAlloc_212_, 15, v_steps_198_);
lean_ctor_set(v_reuseFailAlloc_212_, 16, v_penalties_199_);
lean_ctor_set(v_reuseFailAlloc_212_, 17, v_numReorderRequests_200_);
lean_ctor_set(v_reuseFailAlloc_212_, 18, v_conflict_x3f_201_);
lean_ctor_set(v_reuseFailAlloc_212_, 19, v_diseqSplits_202_);
lean_ctor_set(v_reuseFailAlloc_212_, 20, v_divMod_203_);
lean_ctor_set(v_reuseFailAlloc_212_, 21, v_nonlinearOccs_205_);
lean_ctor_set_uint8(v_reuseFailAlloc_212_, sizeof(void*)*22, v_caseSplits_197_);
lean_ctor_set_uint8(v_reuseFailAlloc_212_, sizeof(void*)*22 + 1, v_usedCommRing_204_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_214_, lean_object* v_vals_215_, lean_object* v_k_216_, lean_object* v_miss_217_, size_t v_i_218_){
_start:
{
size_t v___x_219_; uint8_t v___x_220_; 
v___x_219_ = lean_array_size(v_keys_214_);
v___x_220_ = lean_usize_dec_lt(v_i_218_, v___x_219_);
if (v___x_220_ == 0)
{
lean_inc(v_miss_217_);
return v_miss_217_;
}
else
{
lean_object* v_key_221_; size_t v___x_222_; size_t v___x_223_; uint8_t v___x_224_; 
v_key_221_ = lean_array_uget_borrowed(v_keys_214_, v_i_218_);
v___x_222_ = lean_ptr_addr(v_k_216_);
v___x_223_ = lean_ptr_addr(v_key_221_);
v___x_224_ = lean_usize_dec_eq(v___x_222_, v___x_223_);
if (v___x_224_ == 0)
{
size_t v___x_225_; size_t v___x_226_; 
v___x_225_ = ((size_t)1ULL);
v___x_226_ = lean_usize_add(v_i_218_, v___x_225_);
v_i_218_ = v___x_226_;
goto _start;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_array_uget_borrowed(v_vals_215_, v_i_218_);
lean_inc(v___x_228_);
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
return v___x_229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_230_, lean_object* v_vals_231_, lean_object* v_k_232_, lean_object* v_miss_233_, lean_object* v_i_234_){
_start:
{
size_t v_i_boxed_235_; lean_object* v_res_236_; 
v_i_boxed_235_ = lean_unbox_usize(v_i_234_);
lean_dec(v_i_234_);
v_res_236_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg(v_keys_230_, v_vals_231_, v_k_232_, v_miss_233_, v_i_boxed_235_);
lean_dec(v_miss_233_);
lean_dec_ref(v_k_232_);
lean_dec_ref(v_vals_231_);
lean_dec_ref(v_keys_230_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg(lean_object* v_x_237_, size_t v_x_238_, lean_object* v_x_239_){
_start:
{
if (lean_ptr_tag(v_x_237_) == 0)
{
lean_object* v_es_240_; lean_object* v___x_241_; size_t v___x_242_; size_t v___x_243_; lean_object* v_j_244_; lean_object* v___x_245_; 
v_es_240_ = lean_ctor_get(v_x_237_, 0);
v___x_241_ = lean_box(2);
v___x_242_ = ((size_t)31ULL);
v___x_243_ = lean_usize_land(v_x_238_, v___x_242_);
v_j_244_ = lean_usize_to_nat(v___x_243_);
v___x_245_ = lean_array_get_borrowed(v___x_241_, v_es_240_, v_j_244_);
lean_dec(v_j_244_);
switch(lean_obj_tag(v___x_245_))
{
case 0:
{
lean_object* v_key_246_; lean_object* v_val_247_; size_t v___x_248_; size_t v___x_249_; uint8_t v___x_250_; 
v_key_246_ = lean_ctor_get(v___x_245_, 0);
v_val_247_ = lean_ctor_get(v___x_245_, 1);
v___x_248_ = lean_ptr_addr(v_x_239_);
v___x_249_ = lean_ptr_addr(v_key_246_);
v___x_250_ = lean_usize_dec_eq(v___x_248_, v___x_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; 
v___x_251_ = lean_box(0);
return v___x_251_;
}
else
{
lean_object* v___x_252_; 
lean_inc(v_val_247_);
v___x_252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_252_, 0, v_val_247_);
return v___x_252_;
}
}
case 1:
{
lean_object* v_node_253_; size_t v___x_254_; size_t v___x_255_; 
v_node_253_ = lean_ctor_get(v___x_245_, 0);
v___x_254_ = ((size_t)5ULL);
v___x_255_ = lean_usize_shift_right(v_x_238_, v___x_254_);
v_x_237_ = v_node_253_;
v_x_238_ = v___x_255_;
goto _start;
}
case 2:
{
lean_object* v___x_257_; 
v___x_257_ = lean_box(0);
return v___x_257_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_258_; lean_object* v_vs_259_; lean_object* v___x_260_; size_t v_i_261_; lean_object* v___x_262_; 
v_ks_258_ = lean_ctor_get(v_x_237_, 0);
v_vs_259_ = lean_ctor_get(v_x_237_, 1);
v___x_260_ = lean_box(0);
v_i_261_ = ((size_t)0ULL);
v___x_262_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg(v_ks_258_, v_vs_259_, v_x_239_, v___x_260_, v_i_261_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg___boxed(lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_x_265_){
_start:
{
size_t v_x_7697__boxed_266_; lean_object* v_res_267_; 
v_x_7697__boxed_266_ = lean_unbox_usize(v_x_264_);
lean_dec(v_x_264_);
v_res_267_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg(v_x_263_, v_x_7697__boxed_266_, v_x_265_);
lean_dec_ref(v_x_265_);
lean_dec_ref(v_x_263_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(lean_object* v_x_268_, lean_object* v_x_269_){
_start:
{
size_t v___x_270_; size_t v___x_271_; size_t v___x_272_; uint64_t v___x_273_; size_t v___x_274_; lean_object* v___x_275_; 
v___x_270_ = lean_ptr_addr(v_x_269_);
v___x_271_ = ((size_t)3ULL);
v___x_272_ = lean_usize_shift_right(v___x_270_, v___x_271_);
v___x_273_ = lean_usize_to_uint64(v___x_272_);
v___x_274_ = lean_uint64_to_usize(v___x_273_);
v___x_275_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg(v_x_268_, v___x_274_, v_x_269_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg___boxed(lean_object* v_x_276_, lean_object* v_x_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(v_x_276_, v_x_277_);
lean_dec_ref(v_x_277_);
lean_dec_ref(v_x_276_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(lean_object* v_e_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_280_, v_a_288_);
if (lean_ptr_tag(v___x_291_) == 0)
{
lean_object* v_a_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_362_; 
v_a_292_ = lean_ctor_get(v___x_291_, 0);
v_isSharedCheck_362_ = !lean_is_exclusive(v___x_291_);
if (v_isSharedCheck_362_ == 0)
{
v___x_294_ = v___x_291_;
v_isShared_295_ = v_isSharedCheck_362_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_a_292_);
lean_dec(v___x_291_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_362_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v_natToIntMap_296_; lean_object* v___x_297_; 
v_natToIntMap_296_ = lean_ctor_get(v_a_292_, 3);
lean_inc_ref(v_natToIntMap_296_);
lean_dec(v_a_292_);
v___x_297_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(v_natToIntMap_296_, v_e_279_);
lean_dec_ref(v_natToIntMap_296_);
if (lean_obj_tag(v___x_297_) == 1)
{
lean_object* v_val_298_; lean_object* v___x_300_; 
lean_dec_ref(v_e_279_);
v_val_298_ = lean_ctor_get(v___x_297_, 0);
lean_inc(v_val_298_);
lean_dec_ref_known(v___x_297_, 1);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 0, v_val_298_);
v___x_300_ = v___x_294_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_val_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
else
{
lean_object* v___x_302_; lean_object* v___x_303_; 
lean_dec(v___x_297_);
lean_del_object(v___x_294_);
lean_inc_ref(v_e_279_);
v___x_302_ = l_Lean_mkIntNatCast(v_e_279_);
v___x_303_ = l_Lean_Meta_Sym_shareCommon(v___x_302_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_303_) == 0)
{
lean_object* v_a_304_; lean_object* v___x_305_; lean_object* v___f_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v_a_304_ = lean_ctor_get(v___x_303_, 0);
lean_inc_n(v_a_304_, 2);
lean_dec_ref_known(v___x_303_, 1);
v___x_305_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl(v_a_304_);
lean_inc_ref(v___x_305_);
lean_inc_ref(v_e_279_);
v___f_306_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___lam__0), 3, 2);
lean_closure_set(v___f_306_, 0, v_e_279_);
lean_closure_set(v___f_306_, 1, v___x_305_);
v___x_307_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
v___x_308_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_307_, v___f_306_, v_a_280_);
if (lean_ptr_tag(v___x_308_) == 0)
{
lean_object* v___x_309_; 
lean_dec_ref_known(v___x_308_, 1);
v___x_309_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_279_, v_a_280_);
if (lean_ptr_tag(v___x_309_) == 0)
{
lean_object* v_a_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___x_309_, 1);
v___x_311_ = lean_box(0);
v___x_312_ = lean_grind_internalize(v_a_304_, v_a_310_, v___x_311_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_312_) == 0)
{
lean_object* v___x_313_; 
lean_dec_ref_known(v___x_312_, 1);
v___x_313_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_307_, v_e_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_313_) == 0)
{
lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_320_; 
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; 
v_unused_321_ = lean_ctor_get(v___x_313_, 0);
lean_dec(v_unused_321_);
v___x_315_ = v___x_313_;
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
else
{
lean_dec(v___x_313_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_320_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_318_; 
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 0, v___x_305_);
v___x_318_ = v___x_315_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_305_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
else
{
lean_object* v_a_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_329_; 
lean_dec_ref(v___x_305_);
v_a_322_ = lean_ctor_get(v___x_313_, 0);
v_isSharedCheck_329_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_329_ == 0)
{
v___x_324_ = v___x_313_;
v_isShared_325_ = v_isSharedCheck_329_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_a_322_);
lean_dec(v___x_313_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_329_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___x_327_; 
if (v_isShared_325_ == 0)
{
v___x_327_ = v___x_324_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_a_322_);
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
else
{
lean_object* v_a_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_337_; 
lean_dec_ref(v___x_305_);
lean_dec_ref(v_e_279_);
v_a_330_ = lean_ctor_get(v___x_312_, 0);
v_isSharedCheck_337_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_337_ == 0)
{
v___x_332_ = v___x_312_;
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_a_330_);
lean_dec(v___x_312_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_337_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_335_; 
if (v_isShared_333_ == 0)
{
v___x_335_ = v___x_332_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_a_330_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
else
{
lean_object* v_a_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_345_; 
lean_dec_ref(v___x_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_e_279_);
v_a_338_ = lean_ctor_get(v___x_309_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_309_);
if (v_isSharedCheck_345_ == 0)
{
v___x_340_ = v___x_309_;
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_a_338_);
lean_dec(v___x_309_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_343_; 
if (v_isShared_341_ == 0)
{
v___x_343_ = v___x_340_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v_a_338_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
}
else
{
lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
lean_dec_ref(v___x_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_e_279_);
v_a_346_ = lean_ctor_get(v___x_308_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_308_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_dec(v___x_308_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
else
{
lean_object* v_a_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_361_; 
lean_dec_ref(v_e_279_);
v_a_354_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_361_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_361_ == 0)
{
v___x_356_ = v___x_303_;
v_isShared_357_ = v_isSharedCheck_361_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_a_354_);
lean_dec(v___x_303_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_361_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_359_; 
if (v_isShared_357_ == 0)
{
v___x_359_ = v___x_356_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_a_354_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
}
}
}
else
{
lean_object* v_a_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_370_; 
lean_dec_ref(v_e_279_);
v_a_363_ = lean_ctor_get(v___x_291_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v___x_291_);
if (v_isSharedCheck_370_ == 0)
{
v___x_365_ = v___x_291_;
v_isShared_366_ = v_isSharedCheck_370_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_a_363_);
lean_dec(v___x_291_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_370_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_368_; 
if (v_isShared_366_ == 0)
{
v___x_368_ = v___x_365_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_a_363_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___boxed(lean_object* v_e_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v_e_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec(v_a_373_);
lean_dec(v_a_372_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0(lean_object* v_00_u03b2_384_, lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(v_x_385_, v_x_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___boxed(lean_object* v_00_u03b2_388_, lean_object* v_x_389_, lean_object* v_x_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0(v_00_u03b2_388_, v_x_389_, v_x_390_);
lean_dec_ref(v_x_390_);
lean_dec_ref(v_x_389_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1(lean_object* v_00_u03b2_392_, lean_object* v_x_393_, lean_object* v_x_394_, lean_object* v_x_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1___redArg(v_x_393_, v_x_394_, v_x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0(lean_object* v_00_u03b2_397_, lean_object* v_x_398_, size_t v_x_399_, lean_object* v_x_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg(v_x_398_, v_x_399_, v_x_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_402_, lean_object* v_x_403_, lean_object* v_x_404_, lean_object* v_x_405_){
_start:
{
size_t v_x_7946__boxed_406_; lean_object* v_res_407_; 
v_x_7946__boxed_406_ = lean_unbox_usize(v_x_404_);
lean_dec(v_x_404_);
v_res_407_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0(v_00_u03b2_402_, v_x_403_, v_x_7946__boxed_406_, v_x_405_);
lean_dec_ref(v_x_405_);
lean_dec_ref(v_x_403_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2(lean_object* v_00_u03b2_408_, lean_object* v_x_409_, size_t v_x_410_, size_t v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(v_x_409_, v_x_410_, v_x_411_, v_x_412_, v_x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_415_, lean_object* v_x_416_, lean_object* v_x_417_, lean_object* v_x_418_, lean_object* v_x_419_, lean_object* v_x_420_){
_start:
{
size_t v_x_7957__boxed_421_; size_t v_x_7958__boxed_422_; lean_object* v_res_423_; 
v_x_7957__boxed_421_ = lean_unbox_usize(v_x_417_);
lean_dec(v_x_417_);
v_x_7958__boxed_422_ = lean_unbox_usize(v_x_418_);
lean_dec(v_x_418_);
v_res_423_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2(v_00_u03b2_415_, v_x_416_, v_x_7957__boxed_421_, v_x_7958__boxed_422_, v_x_419_, v_x_420_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_424_, lean_object* v_keys_425_, lean_object* v_vals_426_, lean_object* v_heq_427_, lean_object* v_k_428_, lean_object* v_miss_429_, size_t v_i_430_){
_start:
{
lean_object* v___x_431_; 
v___x_431_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg(v_keys_425_, v_vals_426_, v_k_428_, v_miss_429_, v_i_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_432_, lean_object* v_keys_433_, lean_object* v_vals_434_, lean_object* v_heq_435_, lean_object* v_k_436_, lean_object* v_miss_437_, lean_object* v_i_438_){
_start:
{
size_t v_i_boxed_439_; lean_object* v_res_440_; 
v_i_boxed_439_ = lean_unbox_usize(v_i_438_);
lean_dec(v_i_438_);
v_res_440_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1(v_00_u03b2_432_, v_keys_433_, v_vals_434_, v_heq_435_, v_k_436_, v_miss_437_, v_i_boxed_439_);
lean_dec(v_miss_437_);
lean_dec_ref(v_k_436_);
lean_dec_ref(v_vals_434_);
lean_dec_ref(v_keys_433_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_441_, lean_object* v_n_442_, lean_object* v_k_443_, lean_object* v_v_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4___redArg(v_n_442_, v_k_443_, v_v_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_446_, size_t v_depth_447_, lean_object* v_keys_448_, lean_object* v_vals_449_, lean_object* v_heq_450_, lean_object* v_i_451_, lean_object* v_entries_452_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg(v_depth_447_, v_keys_448_, v_vals_449_, v_i_451_, v_entries_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_454_, lean_object* v_depth_455_, lean_object* v_keys_456_, lean_object* v_vals_457_, lean_object* v_heq_458_, lean_object* v_i_459_, lean_object* v_entries_460_){
_start:
{
size_t v_depth_boxed_461_; lean_object* v_res_462_; 
v_depth_boxed_461_ = lean_unbox_usize(v_depth_455_);
lean_dec(v_depth_455_);
v_res_462_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5(v_00_u03b2_454_, v_depth_boxed_461_, v_keys_456_, v_vals_457_, v_heq_458_, v_i_459_, v_entries_460_);
lean_dec_ref(v_vals_457_);
lean_dec_ref(v_keys_456_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_463_, lean_object* v_x_464_, lean_object* v_x_465_, lean_object* v_x_466_, lean_object* v_x_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5___redArg(v_x_464_, v_x_465_, v_x_466_, v_x_467_);
return v___x_468_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_472_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4);
v___x_473_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__1));
v___x_474_ = l_Lean_mkConst(v___x_473_, v___x_472_);
return v___x_474_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_475_ = l_Lean_Int_mkType;
v___x_476_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2);
v___x_477_ = l_Lean_Expr_app___override(v___x_476_, v___x_475_);
return v___x_477_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte(void){
_start:
{
lean_object* v___x_478_; 
v___x_478_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(lean_object* v_e_479_, lean_object* v_e_x27_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_Meta_Sym_shareCommon(v_e_x27_480_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
if (lean_ptr_tag(v___x_492_) == 0)
{
lean_object* v_a_493_; lean_object* v___x_494_; 
v_a_493_ = lean_ctor_get(v___x_492_, 0);
lean_inc(v_a_493_);
lean_dec_ref_known(v___x_492_, 1);
v___x_494_ = l_Lean_Meta_Grind_getGeneration___redArg(v_e_479_, v_a_481_);
if (lean_ptr_tag(v___x_494_) == 0)
{
lean_object* v_a_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
v_a_495_ = lean_ctor_get(v___x_494_, 0);
lean_inc(v_a_495_);
lean_dec_ref_known(v___x_494_, 1);
v___x_496_ = lean_box(0);
lean_inc(v_a_493_);
v___x_497_ = lean_grind_internalize(v_a_493_, v_a_495_, v___x_496_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
if (lean_ptr_tag(v___x_497_) == 0)
{
lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_504_; 
v_isSharedCheck_504_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_504_ == 0)
{
lean_object* v_unused_505_; 
v_unused_505_ = lean_ctor_get(v___x_497_, 0);
lean_dec(v_unused_505_);
v___x_499_ = v___x_497_;
v_isShared_500_ = v_isSharedCheck_504_;
goto v_resetjp_498_;
}
else
{
lean_dec(v___x_497_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_504_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_502_; 
if (v_isShared_500_ == 0)
{
lean_ctor_set(v___x_499_, 0, v_a_493_);
v___x_502_ = v___x_499_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_a_493_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_513_; 
lean_dec(v_a_493_);
v_a_506_ = lean_ctor_get(v___x_497_, 0);
v_isSharedCheck_513_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_513_ == 0)
{
v___x_508_ = v___x_497_;
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_a_506_);
lean_dec(v___x_497_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_511_; 
if (v_isShared_509_ == 0)
{
v___x_511_ = v___x_508_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v_a_506_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
}
}
else
{
lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_521_; 
lean_dec(v_a_493_);
v_a_514_ = lean_ctor_get(v___x_494_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___x_494_);
if (v_isSharedCheck_521_ == 0)
{
v___x_516_ = v___x_494_;
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_dec(v___x_494_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_514_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
else
{
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage___boxed(lean_object* v_e_522_, lean_object* v_e_x27_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_){
_start:
{
lean_object* v_res_535_; 
v_res_535_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_522_, v_e_x27_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
lean_dec(v_a_533_);
lean_dec_ref(v_a_532_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_e_522_);
return v_res_535_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_543_ = lean_box(0);
v___x_544_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3));
v___x_545_ = l_Lean_mkConst(v___x_544_, v___x_543_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0(lean_object* v_e_546_, lean_object* v_toPure_547_, lean_object* v_toVar_548_, lean_object* v_____do__lift_549_){
_start:
{
if (lean_obj_tag(v_____do__lift_549_) == 1)
{
lean_object* v_val_550_; lean_object* v___x_551_; lean_object* v_h_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
lean_dec(v_toVar_548_);
v_val_550_ = lean_ctor_get(v_____do__lift_549_, 0);
lean_inc(v_val_550_);
lean_dec_ref_known(v_____do__lift_549_, 1);
v___x_551_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4);
v_h_552_ = l_Lean_Expr_app___override(v___x_551_, v_e_546_);
v___x_553_ = lean_nat_to_int(v_val_550_);
v___x_554_ = l_Lean_mkIntLit(v___x_553_);
lean_dec(v___x_553_);
v___x_555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
lean_ctor_set(v___x_555_, 1, v_h_552_);
v___x_556_ = lean_apply_2(v_toPure_547_, lean_box(0), v___x_555_);
return v___x_556_;
}
else
{
lean_object* v___x_557_; 
lean_dec(v_____do__lift_549_);
lean_dec(v_toPure_547_);
v___x_557_ = lean_apply_1(v_toVar_548_, v_e_546_);
return v___x_557_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_563_ = lean_box(0);
v___x_564_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1));
v___x_565_ = l_Lean_mkConst(v___x_564_, v___x_563_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1(lean_object* v_arg_566_, lean_object* v_arg_567_, lean_object* v_fst_568_, lean_object* v_snd_569_, lean_object* v_toPure_570_, lean_object* v_____x_571_){
_start:
{
lean_object* v_fst_572_; lean_object* v_snd_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_584_; 
v_fst_572_ = lean_ctor_get(v_____x_571_, 0);
v_snd_573_ = lean_ctor_get(v_____x_571_, 1);
v_isSharedCheck_584_ = !lean_is_exclusive(v_____x_571_);
if (v_isSharedCheck_584_ == 0)
{
v___x_575_ = v_____x_571_;
v_isShared_576_ = v_isSharedCheck_584_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_snd_573_);
lean_inc(v_fst_572_);
lean_dec(v_____x_571_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_584_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_577_; lean_object* v_h_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_577_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2);
lean_inc(v_fst_572_);
lean_inc_ref(v_fst_568_);
v_h_578_ = l_Lean_mkApp6(v___x_577_, v_arg_566_, v_arg_567_, v_fst_568_, v_fst_572_, v_snd_569_, v_snd_573_);
v___x_579_ = l_Lean_mkIntAdd(v_fst_568_, v_fst_572_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v_h_578_);
lean_ctor_set(v___x_575_, 0, v___x_579_);
v___x_581_ = v___x_575_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_h_578_);
v___x_581_ = v_reuseFailAlloc_583_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
lean_object* v___x_582_; 
v___x_582_ = lean_apply_2(v_toPure_570_, lean_box(0), v___x_581_);
return v___x_582_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7(lean_object* v_h_585_, lean_object* v_toPure_586_, lean_object* v_____do__lift_587_){
_start:
{
lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_588_, 0, v_____do__lift_587_);
lean_ctor_set(v___x_588_, 1, v_h_585_);
v___x_589_ = lean_apply_2(v_toPure_586_, lean_box(0), v___x_588_);
return v___x_589_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_595_ = lean_box(0);
v___x_596_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1));
v___x_597_ = l_Lean_mkConst(v___x_596_, v___x_595_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11(lean_object* v_arg_598_, lean_object* v_arg_599_, lean_object* v_fst_600_, lean_object* v_snd_601_, lean_object* v_toPure_602_, lean_object* v_image_603_, lean_object* v_e_604_, lean_object* v_toBind_605_, lean_object* v_____x_606_){
_start:
{
lean_object* v_fst_607_; lean_object* v_snd_608_; lean_object* v___x_609_; lean_object* v_h_610_; lean_object* v___f_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v_fst_607_ = lean_ctor_get(v_____x_606_, 0);
lean_inc_n(v_fst_607_, 2);
v_snd_608_ = lean_ctor_get(v_____x_606_, 1);
lean_inc(v_snd_608_);
lean_dec_ref(v_____x_606_);
v___x_609_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2);
lean_inc_ref(v_fst_600_);
v_h_610_ = l_Lean_mkApp6(v___x_609_, v_arg_598_, v_arg_599_, v_fst_600_, v_fst_607_, v_snd_601_, v_snd_608_);
v___f_611_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7), 3, 2);
lean_closure_set(v___f_611_, 0, v_h_610_);
lean_closure_set(v___f_611_, 1, v_toPure_602_);
v___x_612_ = l_Lean_mkIntMod(v_fst_600_, v_fst_607_);
v___x_613_ = lean_apply_2(v_image_603_, v_e_604_, v___x_612_);
v___x_614_ = lean_apply_4(v_toBind_605_, lean_box(0), lean_box(0), v___x_613_, v___f_611_);
return v___x_614_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2(void){
_start:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_620_ = lean_box(0);
v___x_621_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1));
v___x_622_ = l_Lean_mkConst(v___x_621_, v___x_620_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6(lean_object* v_arg_623_, lean_object* v_arg_624_, lean_object* v_fst_625_, lean_object* v_snd_626_, lean_object* v_toPure_627_, lean_object* v_image_628_, lean_object* v_e_629_, lean_object* v_toBind_630_, lean_object* v_____x_631_){
_start:
{
lean_object* v_fst_632_; lean_object* v_snd_633_; lean_object* v___x_634_; lean_object* v_h_635_; lean_object* v___f_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v_fst_632_ = lean_ctor_get(v_____x_631_, 0);
lean_inc_n(v_fst_632_, 2);
v_snd_633_ = lean_ctor_get(v_____x_631_, 1);
lean_inc(v_snd_633_);
lean_dec_ref(v_____x_631_);
v___x_634_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2);
lean_inc_ref(v_fst_625_);
v_h_635_ = l_Lean_mkApp6(v___x_634_, v_arg_623_, v_arg_624_, v_fst_625_, v_fst_632_, v_snd_626_, v_snd_633_);
v___f_636_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7), 3, 2);
lean_closure_set(v___f_636_, 0, v_h_635_);
lean_closure_set(v___f_636_, 1, v_toPure_627_);
v___x_637_ = l_Lean_mkIntDiv(v_fst_625_, v_fst_632_);
v___x_638_ = lean_apply_2(v_image_628_, v_e_629_, v___x_637_);
v___x_639_ = lean_apply_4(v_toBind_630_, lean_box(0), lean_box(0), v___x_638_, v___f_636_);
return v___x_639_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2(void){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_645_ = lean_box(0);
v___x_646_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1));
v___x_647_ = l_Lean_mkConst(v___x_646_, v___x_645_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13(lean_object* v_arg_648_, lean_object* v_arg_649_, lean_object* v_toPure_650_, lean_object* v_image_651_, lean_object* v_e_652_, lean_object* v_toBind_653_, lean_object* v_____x_654_){
_start:
{
lean_object* v_fst_655_; lean_object* v_snd_656_; lean_object* v___x_657_; lean_object* v_h_658_; lean_object* v___f_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; 
v_fst_655_ = lean_ctor_get(v_____x_654_, 0);
lean_inc_n(v_fst_655_, 2);
v_snd_656_ = lean_ctor_get(v_____x_654_, 1);
lean_inc(v_snd_656_);
lean_dec_ref(v_____x_654_);
v___x_657_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2);
lean_inc_ref(v_arg_649_);
v_h_658_ = l_Lean_mkApp4(v___x_657_, v_arg_648_, v_arg_649_, v_fst_655_, v_snd_656_);
v___f_659_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7), 3, 2);
lean_closure_set(v___f_659_, 0, v_h_658_);
lean_closure_set(v___f_659_, 1, v_toPure_650_);
v___x_660_ = l_Lean_mkIntPowNat(v_fst_655_, v_arg_649_);
v___x_661_ = lean_apply_2(v_image_651_, v_e_652_, v___x_660_);
v___x_662_ = lean_apply_4(v_toBind_653_, lean_box(0), lean_box(0), v___x_661_, v___f_659_);
return v___x_662_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2(void){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_668_ = lean_box(0);
v___x_669_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1));
v___x_670_ = l_Lean_mkConst(v___x_669_, v___x_668_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4(lean_object* v_arg_671_, lean_object* v_arg_672_, lean_object* v_fst_673_, lean_object* v_snd_674_, lean_object* v_toPure_675_, lean_object* v_____x_676_){
_start:
{
lean_object* v_fst_677_; lean_object* v_snd_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_689_; 
v_fst_677_ = lean_ctor_get(v_____x_676_, 0);
v_snd_678_ = lean_ctor_get(v_____x_676_, 1);
v_isSharedCheck_689_ = !lean_is_exclusive(v_____x_676_);
if (v_isSharedCheck_689_ == 0)
{
v___x_680_ = v_____x_676_;
v_isShared_681_ = v_isSharedCheck_689_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_snd_678_);
lean_inc(v_fst_677_);
lean_dec(v_____x_676_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_689_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v_h_683_; lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_682_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2);
lean_inc(v_fst_677_);
lean_inc_ref(v_fst_673_);
v_h_683_ = l_Lean_mkApp6(v___x_682_, v_arg_671_, v_arg_672_, v_fst_673_, v_fst_677_, v_snd_674_, v_snd_678_);
v___x_684_ = l_Lean_mkIntMul(v_fst_673_, v_fst_677_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 1, v_h_683_);
lean_ctor_set(v___x_680_, 0, v___x_684_);
v___x_686_ = v___x_680_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v___x_684_);
lean_ctor_set(v_reuseFailAlloc_688_, 1, v_h_683_);
v___x_686_ = v_reuseFailAlloc_688_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_687_; 
v___x_687_ = lean_apply_2(v_toPure_675_, lean_box(0), v___x_686_);
return v___x_687_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3(lean_object* v_toVar_720_, lean_object* v_e_721_, lean_object* v_inst_722_, lean_object* v_inst_723_, lean_object* v_image_724_, lean_object* v_arg_725_, lean_object* v_toBind_726_, lean_object* v___f_727_, uint8_t v_____do__lift_728_){
_start:
{
if (v_____do__lift_728_ == 0)
{
lean_object* v___x_729_; 
lean_dec(v___f_727_);
lean_dec(v_toBind_726_);
lean_dec_ref(v_arg_725_);
lean_dec(v_image_724_);
lean_dec(v_inst_723_);
lean_dec_ref(v_inst_722_);
v___x_729_ = lean_apply_1(v_toVar_720_, v_e_721_);
return v___x_729_;
}
else
{
lean_object* v___x_730_; lean_object* v___x_731_; 
lean_dec_ref(v_e_721_);
v___x_730_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_722_, v_inst_723_, v_toVar_720_, v_image_724_, v_arg_725_);
v___x_731_ = lean_apply_4(v_toBind_726_, lean_box(0), lean_box(0), v___x_730_, v___f_727_);
return v___x_731_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed(lean_object* v_toVar_732_, lean_object* v_e_733_, lean_object* v_inst_734_, lean_object* v_inst_735_, lean_object* v_image_736_, lean_object* v_arg_737_, lean_object* v_toBind_738_, lean_object* v___f_739_, lean_object* v_____do__lift_740_){
_start:
{
uint8_t v_____do__lift_1888__boxed_741_; lean_object* v_res_742_; 
v_____do__lift_1888__boxed_741_ = lean_unbox(v_____do__lift_740_);
v_res_742_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3(v_toVar_732_, v_e_733_, v_inst_734_, v_inst_735_, v_image_736_, v_arg_737_, v_toBind_738_, v___f_739_, v_____do__lift_1888__boxed_741_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__5(lean_object* v_arg_743_, lean_object* v_arg_744_, lean_object* v_toPure_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_toVar_748_, lean_object* v_image_749_, lean_object* v_toBind_750_, lean_object* v_____x_751_){
_start:
{
lean_object* v_fst_752_; lean_object* v_snd_753_; lean_object* v___f_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v_fst_752_ = lean_ctor_get(v_____x_751_, 0);
lean_inc(v_fst_752_);
v_snd_753_ = lean_ctor_get(v_____x_751_, 1);
lean_inc(v_snd_753_);
lean_dec_ref(v_____x_751_);
lean_inc_ref(v_arg_744_);
v___f_754_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4), 6, 5);
lean_closure_set(v___f_754_, 0, v_arg_743_);
lean_closure_set(v___f_754_, 1, v_arg_744_);
lean_closure_set(v___f_754_, 2, v_fst_752_);
lean_closure_set(v___f_754_, 3, v_snd_753_);
lean_closure_set(v___f_754_, 4, v_toPure_745_);
v___x_755_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_746_, v_inst_747_, v_toVar_748_, v_image_749_, v_arg_744_);
v___x_756_ = lean_apply_4(v_toBind_750_, lean_box(0), lean_box(0), v___x_755_, v___f_754_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__8(lean_object* v_arg_757_, lean_object* v_arg_758_, lean_object* v_toPure_759_, lean_object* v_image_760_, lean_object* v_e_761_, lean_object* v_toBind_762_, lean_object* v_inst_763_, lean_object* v_inst_764_, lean_object* v_toVar_765_, lean_object* v_____x_766_){
_start:
{
lean_object* v_fst_767_; lean_object* v_snd_768_; lean_object* v___f_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v_fst_767_ = lean_ctor_get(v_____x_766_, 0);
lean_inc(v_fst_767_);
v_snd_768_ = lean_ctor_get(v_____x_766_, 1);
lean_inc(v_snd_768_);
lean_dec_ref(v_____x_766_);
lean_inc(v_toBind_762_);
lean_inc(v_image_760_);
lean_inc_ref(v_arg_758_);
v___f_769_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6), 9, 8);
lean_closure_set(v___f_769_, 0, v_arg_757_);
lean_closure_set(v___f_769_, 1, v_arg_758_);
lean_closure_set(v___f_769_, 2, v_fst_767_);
lean_closure_set(v___f_769_, 3, v_snd_768_);
lean_closure_set(v___f_769_, 4, v_toPure_759_);
lean_closure_set(v___f_769_, 5, v_image_760_);
lean_closure_set(v___f_769_, 6, v_e_761_);
lean_closure_set(v___f_769_, 7, v_toBind_762_);
v___x_770_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_763_, v_inst_764_, v_toVar_765_, v_image_760_, v_arg_758_);
v___x_771_ = lean_apply_4(v_toBind_762_, lean_box(0), lean_box(0), v___x_770_, v___f_769_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__9(lean_object* v_arg_772_, lean_object* v_arg_773_, lean_object* v_toPure_774_, lean_object* v_image_775_, lean_object* v_e_776_, lean_object* v_toBind_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_toVar_780_, lean_object* v_____x_781_){
_start:
{
lean_object* v_fst_782_; lean_object* v_snd_783_; lean_object* v___f_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
v_fst_782_ = lean_ctor_get(v_____x_781_, 0);
lean_inc(v_fst_782_);
v_snd_783_ = lean_ctor_get(v_____x_781_, 1);
lean_inc(v_snd_783_);
lean_dec_ref(v_____x_781_);
lean_inc(v_toBind_777_);
lean_inc(v_image_775_);
lean_inc_ref(v_arg_773_);
v___f_784_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11), 9, 8);
lean_closure_set(v___f_784_, 0, v_arg_772_);
lean_closure_set(v___f_784_, 1, v_arg_773_);
lean_closure_set(v___f_784_, 2, v_fst_782_);
lean_closure_set(v___f_784_, 3, v_snd_783_);
lean_closure_set(v___f_784_, 4, v_toPure_774_);
lean_closure_set(v___f_784_, 5, v_image_775_);
lean_closure_set(v___f_784_, 6, v_e_776_);
lean_closure_set(v___f_784_, 7, v_toBind_777_);
v___x_785_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_778_, v_inst_779_, v_toVar_780_, v_image_775_, v_arg_773_);
v___x_786_ = lean_apply_4(v_toBind_777_, lean_box(0), lean_box(0), v___x_785_, v___f_784_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12(lean_object* v_toVar_787_, lean_object* v_e_788_, lean_object* v_toPure_789_, lean_object* v_inst_790_, lean_object* v_inst_791_, lean_object* v_image_792_, lean_object* v_toBind_793_, lean_object* v___f_794_, lean_object* v_____x_795_){
_start:
{
lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_796_ = l_Lean_Expr_cleanupAnnotations(v_____x_795_);
v___x_797_ = l_Lean_Expr_isApp(v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; 
lean_dec_ref(v___x_796_);
lean_dec(v___f_794_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_798_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_798_;
}
else
{
lean_object* v___x_799_; uint8_t v___x_800_; 
v___x_799_ = l_Lean_Expr_appFnCleanup___redArg(v___x_796_);
v___x_800_ = l_Lean_Expr_isApp(v___x_799_);
if (v___x_800_ == 0)
{
lean_object* v___x_801_; 
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_796_);
lean_dec(v___f_794_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_801_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_801_;
}
else
{
lean_object* v___x_802_; uint8_t v___x_803_; 
v___x_802_ = l_Lean_Expr_appFnCleanup___redArg(v___x_799_);
v___x_803_ = l_Lean_Expr_isApp(v___x_802_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; 
lean_dec_ref(v___x_802_);
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_796_);
lean_dec(v___f_794_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_804_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_804_;
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_805_ = l_Lean_Expr_appFnCleanup___redArg(v___x_802_);
v___x_806_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_807_ = l_Lean_Expr_isConstOf(v___x_805_, v___x_806_);
if (v___x_807_ == 0)
{
uint8_t v___x_808_; 
lean_dec(v___f_794_);
v___x_808_ = l_Lean_Expr_isApp(v___x_805_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; 
lean_dec_ref(v___x_805_);
lean_dec_ref(v___x_802_);
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_796_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_809_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_809_;
}
else
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = l_Lean_Expr_appFnCleanup___redArg(v___x_805_);
lean_dec_ref(v___x_805_);
v___x_811_ = l_Lean_Expr_isApp(v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; 
lean_dec_ref(v___x_810_);
lean_dec_ref(v___x_802_);
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_796_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_812_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_812_;
}
else
{
lean_object* v___x_813_; uint8_t v___x_814_; 
v___x_813_ = l_Lean_Expr_appFnCleanup___redArg(v___x_810_);
lean_dec_ref(v___x_810_);
v___x_814_ = l_Lean_Expr_isApp(v___x_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; 
lean_dec_ref(v___x_813_);
lean_dec_ref(v___x_802_);
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_796_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_815_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_815_;
}
else
{
lean_object* v_arg_816_; lean_object* v_arg_817_; lean_object* v_arg_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v_arg_816_ = lean_ctor_get(v___x_796_, 1);
lean_inc_ref(v_arg_816_);
lean_dec_ref(v___x_796_);
v_arg_817_ = lean_ctor_get(v___x_799_, 1);
lean_inc_ref(v_arg_817_);
lean_dec_ref(v___x_799_);
v_arg_818_ = lean_ctor_get(v___x_802_, 1);
lean_inc_ref(v_arg_818_);
lean_dec_ref(v___x_802_);
v___x_819_ = l_Lean_Expr_appFnCleanup___redArg(v___x_813_);
lean_dec_ref(v___x_813_);
v___x_820_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_821_ = l_Lean_Expr_isConstOf(v___x_819_, v___x_820_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_823_ = l_Lean_Expr_isConstOf(v___x_819_, v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_824_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_825_ = l_Lean_Expr_isConstOf(v___x_819_, v___x_824_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_826_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_827_ = l_Lean_Expr_isConstOf(v___x_819_, v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_829_ = l_Lean_Expr_isConstOf(v___x_819_, v___x_828_);
lean_dec_ref(v___x_819_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
lean_dec_ref(v_arg_818_);
lean_dec_ref(v_arg_817_);
lean_dec_ref(v_arg_816_);
lean_dec(v_toBind_793_);
lean_dec(v_image_792_);
lean_dec(v_inst_791_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
v___x_830_ = lean_apply_1(v_toVar_787_, v_e_788_);
return v___x_830_;
}
else
{
lean_object* v___f_831_; lean_object* v___f_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; 
lean_inc_n(v_toBind_793_, 2);
lean_inc(v_image_792_);
lean_inc(v_toVar_787_);
lean_inc_n(v_inst_791_, 2);
lean_inc_ref(v_inst_790_);
lean_inc_ref(v_arg_817_);
v___f_831_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__2), 9, 8);
lean_closure_set(v___f_831_, 0, v_arg_817_);
lean_closure_set(v___f_831_, 1, v_arg_816_);
lean_closure_set(v___f_831_, 2, v_toPure_789_);
lean_closure_set(v___f_831_, 3, v_inst_790_);
lean_closure_set(v___f_831_, 4, v_inst_791_);
lean_closure_set(v___f_831_, 5, v_toVar_787_);
lean_closure_set(v___f_831_, 6, v_image_792_);
lean_closure_set(v___f_831_, 7, v_toBind_793_);
v___f_832_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_832_, 0, v_toVar_787_);
lean_closure_set(v___f_832_, 1, v_e_788_);
lean_closure_set(v___f_832_, 2, v_inst_790_);
lean_closure_set(v___f_832_, 3, v_inst_791_);
lean_closure_set(v___f_832_, 4, v_image_792_);
lean_closure_set(v___f_832_, 5, v_arg_817_);
lean_closure_set(v___f_832_, 6, v_toBind_793_);
lean_closure_set(v___f_832_, 7, v___f_831_);
v___x_833_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHAddNat___boxed), 6, 1);
lean_closure_set(v___x_833_, 0, v_arg_818_);
v___x_834_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_833_);
v___x_835_ = lean_apply_4(v_toBind_793_, lean_box(0), lean_box(0), v___x_834_, v___f_832_);
return v___x_835_;
}
}
else
{
lean_object* v___f_836_; lean_object* v___f_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
lean_dec_ref(v___x_819_);
lean_inc_n(v_toBind_793_, 2);
lean_inc(v_image_792_);
lean_inc(v_toVar_787_);
lean_inc_n(v_inst_791_, 2);
lean_inc_ref(v_inst_790_);
lean_inc_ref(v_arg_817_);
v___f_836_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__5), 9, 8);
lean_closure_set(v___f_836_, 0, v_arg_817_);
lean_closure_set(v___f_836_, 1, v_arg_816_);
lean_closure_set(v___f_836_, 2, v_toPure_789_);
lean_closure_set(v___f_836_, 3, v_inst_790_);
lean_closure_set(v___f_836_, 4, v_inst_791_);
lean_closure_set(v___f_836_, 5, v_toVar_787_);
lean_closure_set(v___f_836_, 6, v_image_792_);
lean_closure_set(v___f_836_, 7, v_toBind_793_);
v___f_837_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_837_, 0, v_toVar_787_);
lean_closure_set(v___f_837_, 1, v_e_788_);
lean_closure_set(v___f_837_, 2, v_inst_790_);
lean_closure_set(v___f_837_, 3, v_inst_791_);
lean_closure_set(v___f_837_, 4, v_image_792_);
lean_closure_set(v___f_837_, 5, v_arg_817_);
lean_closure_set(v___f_837_, 6, v_toBind_793_);
lean_closure_set(v___f_837_, 7, v___f_836_);
v___x_838_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHMulNat___boxed), 6, 1);
lean_closure_set(v___x_838_, 0, v_arg_818_);
v___x_839_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_838_);
v___x_840_ = lean_apply_4(v_toBind_793_, lean_box(0), lean_box(0), v___x_839_, v___f_837_);
return v___x_840_;
}
}
else
{
lean_object* v___f_841_; lean_object* v___f_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
lean_dec_ref(v___x_819_);
lean_inc(v_toVar_787_);
lean_inc_n(v_inst_791_, 2);
lean_inc_ref(v_inst_790_);
lean_inc_n(v_toBind_793_, 2);
lean_inc_ref(v_e_788_);
lean_inc(v_image_792_);
lean_inc_ref(v_arg_817_);
v___f_841_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__8), 10, 9);
lean_closure_set(v___f_841_, 0, v_arg_817_);
lean_closure_set(v___f_841_, 1, v_arg_816_);
lean_closure_set(v___f_841_, 2, v_toPure_789_);
lean_closure_set(v___f_841_, 3, v_image_792_);
lean_closure_set(v___f_841_, 4, v_e_788_);
lean_closure_set(v___f_841_, 5, v_toBind_793_);
lean_closure_set(v___f_841_, 6, v_inst_790_);
lean_closure_set(v___f_841_, 7, v_inst_791_);
lean_closure_set(v___f_841_, 8, v_toVar_787_);
v___f_842_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_842_, 0, v_toVar_787_);
lean_closure_set(v___f_842_, 1, v_e_788_);
lean_closure_set(v___f_842_, 2, v_inst_790_);
lean_closure_set(v___f_842_, 3, v_inst_791_);
lean_closure_set(v___f_842_, 4, v_image_792_);
lean_closure_set(v___f_842_, 5, v_arg_817_);
lean_closure_set(v___f_842_, 6, v_toBind_793_);
lean_closure_set(v___f_842_, 7, v___f_841_);
v___x_843_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHDivNat___boxed), 6, 1);
lean_closure_set(v___x_843_, 0, v_arg_818_);
v___x_844_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_843_);
v___x_845_ = lean_apply_4(v_toBind_793_, lean_box(0), lean_box(0), v___x_844_, v___f_842_);
return v___x_845_;
}
}
else
{
lean_object* v___f_846_; lean_object* v___f_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
lean_dec_ref(v___x_819_);
lean_inc(v_toVar_787_);
lean_inc_n(v_inst_791_, 2);
lean_inc_ref(v_inst_790_);
lean_inc_n(v_toBind_793_, 2);
lean_inc_ref(v_e_788_);
lean_inc(v_image_792_);
lean_inc_ref(v_arg_817_);
v___f_846_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__9), 10, 9);
lean_closure_set(v___f_846_, 0, v_arg_817_);
lean_closure_set(v___f_846_, 1, v_arg_816_);
lean_closure_set(v___f_846_, 2, v_toPure_789_);
lean_closure_set(v___f_846_, 3, v_image_792_);
lean_closure_set(v___f_846_, 4, v_e_788_);
lean_closure_set(v___f_846_, 5, v_toBind_793_);
lean_closure_set(v___f_846_, 6, v_inst_790_);
lean_closure_set(v___f_846_, 7, v_inst_791_);
lean_closure_set(v___f_846_, 8, v_toVar_787_);
v___f_847_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_847_, 0, v_toVar_787_);
lean_closure_set(v___f_847_, 1, v_e_788_);
lean_closure_set(v___f_847_, 2, v_inst_790_);
lean_closure_set(v___f_847_, 3, v_inst_791_);
lean_closure_set(v___f_847_, 4, v_image_792_);
lean_closure_set(v___f_847_, 5, v_arg_817_);
lean_closure_set(v___f_847_, 6, v_toBind_793_);
lean_closure_set(v___f_847_, 7, v___f_846_);
v___x_848_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHModNat___boxed), 6, 1);
lean_closure_set(v___x_848_, 0, v_arg_818_);
v___x_849_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_848_);
v___x_850_ = lean_apply_4(v_toBind_793_, lean_box(0), lean_box(0), v___x_849_, v___f_847_);
return v___x_850_;
}
}
else
{
lean_object* v___f_851_; lean_object* v___f_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
lean_dec_ref(v___x_819_);
lean_inc_n(v_toBind_793_, 2);
lean_inc_ref(v_e_788_);
lean_inc(v_image_792_);
lean_inc_ref(v_arg_817_);
v___f_851_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13), 7, 6);
lean_closure_set(v___f_851_, 0, v_arg_817_);
lean_closure_set(v___f_851_, 1, v_arg_816_);
lean_closure_set(v___f_851_, 2, v_toPure_789_);
lean_closure_set(v___f_851_, 3, v_image_792_);
lean_closure_set(v___f_851_, 4, v_e_788_);
lean_closure_set(v___f_851_, 5, v_toBind_793_);
lean_inc(v_inst_791_);
v___f_852_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_852_, 0, v_toVar_787_);
lean_closure_set(v___f_852_, 1, v_e_788_);
lean_closure_set(v___f_852_, 2, v_inst_790_);
lean_closure_set(v___f_852_, 3, v_inst_791_);
lean_closure_set(v___f_852_, 4, v_image_792_);
lean_closure_set(v___f_852_, 5, v_arg_817_);
lean_closure_set(v___f_852_, 6, v_toBind_793_);
lean_closure_set(v___f_852_, 7, v___f_851_);
v___x_853_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHPowNat___boxed), 6, 1);
lean_closure_set(v___x_853_, 0, v_arg_818_);
v___x_854_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_853_);
v___x_855_ = lean_apply_4(v_toBind_793_, lean_box(0), lean_box(0), v___x_854_, v___f_852_);
return v___x_855_;
}
}
}
}
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec_ref(v___x_805_);
lean_dec_ref(v___x_802_);
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_796_);
lean_dec(v_image_792_);
lean_dec_ref(v_inst_790_);
lean_dec(v_toPure_789_);
lean_dec(v_toVar_787_);
v___x_856_ = lean_alloc_closure((void*)(l_Lean_Meta_getNatValue_x3f___boxed), 6, 1);
lean_closure_set(v___x_856_, 0, v_e_788_);
v___x_857_ = lean_apply_2(v_inst_791_, lean_box(0), v___x_856_);
v___x_858_ = lean_apply_4(v_toBind_793_, lean_box(0), lean_box(0), v___x_857_, v___f_794_);
return v___x_858_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___boxed(lean_object* v_toVar_859_, lean_object* v_e_860_, lean_object* v_toPure_861_, lean_object* v_inst_862_, lean_object* v_inst_863_, lean_object* v_image_864_, lean_object* v_toBind_865_, lean_object* v___f_866_, lean_object* v_____x_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12(v_toVar_859_, v_e_860_, v_toPure_861_, v_inst_862_, v_inst_863_, v_image_864_, v_toBind_865_, v___f_866_, v_____x_867_);
lean_dec_ref(v_____x_867_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(lean_object* v_inst_869_, lean_object* v_inst_870_, lean_object* v_toVar_871_, lean_object* v_image_872_, lean_object* v_e_873_){
_start:
{
lean_object* v_toApplicative_874_; lean_object* v_toBind_875_; lean_object* v_toPure_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___f_879_; lean_object* v___f_880_; lean_object* v___x_881_; 
v_toApplicative_874_ = lean_ctor_get(v_inst_869_, 0);
v_toBind_875_ = lean_ctor_get(v_inst_869_, 1);
lean_inc_n(v_toBind_875_, 2);
v_toPure_876_ = lean_ctor_get(v_toApplicative_874_, 1);
lean_inc_n(v_toPure_876_, 2);
lean_inc_ref_n(v_e_873_, 2);
v___x_877_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_877_, 0, v_e_873_);
lean_inc(v_inst_870_);
v___x_878_ = lean_apply_2(v_inst_870_, lean_box(0), v___x_877_);
lean_inc(v_toVar_871_);
v___f_879_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0), 4, 3);
lean_closure_set(v___f_879_, 0, v_e_873_);
lean_closure_set(v___f_879_, 1, v_toPure_876_);
lean_closure_set(v___f_879_, 2, v_toVar_871_);
v___f_880_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___boxed), 9, 8);
lean_closure_set(v___f_880_, 0, v_toVar_871_);
lean_closure_set(v___f_880_, 1, v_e_873_);
lean_closure_set(v___f_880_, 2, v_toPure_876_);
lean_closure_set(v___f_880_, 3, v_inst_869_);
lean_closure_set(v___f_880_, 4, v_inst_870_);
lean_closure_set(v___f_880_, 5, v_image_872_);
lean_closure_set(v___f_880_, 6, v_toBind_875_);
lean_closure_set(v___f_880_, 7, v___f_879_);
v___x_881_ = lean_apply_4(v_toBind_875_, lean_box(0), lean_box(0), v___x_878_, v___f_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__2(lean_object* v_arg_882_, lean_object* v_arg_883_, lean_object* v_toPure_884_, lean_object* v_inst_885_, lean_object* v_inst_886_, lean_object* v_toVar_887_, lean_object* v_image_888_, lean_object* v_toBind_889_, lean_object* v_____x_890_){
_start:
{
lean_object* v_fst_891_; lean_object* v_snd_892_; lean_object* v___f_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v_fst_891_ = lean_ctor_get(v_____x_890_, 0);
lean_inc(v_fst_891_);
v_snd_892_ = lean_ctor_get(v_____x_890_, 1);
lean_inc(v_snd_892_);
lean_dec_ref(v_____x_890_);
lean_inc_ref(v_arg_883_);
v___f_893_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1), 6, 5);
lean_closure_set(v___f_893_, 0, v_arg_882_);
lean_closure_set(v___f_893_, 1, v_arg_883_);
lean_closure_set(v___f_893_, 2, v_fst_891_);
lean_closure_set(v___f_893_, 3, v_snd_892_);
lean_closure_set(v___f_893_, 4, v_toPure_884_);
v___x_894_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_885_, v_inst_886_, v_toVar_887_, v_image_888_, v_arg_883_);
v___x_895_ = lean_apply_4(v_toBind_889_, lean_box(0), lean_box(0), v___x_894_, v___f_893_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux(lean_object* v_m_896_, lean_object* v_inst_897_, lean_object* v_inst_898_, lean_object* v_toVar_899_, lean_object* v_image_900_, lean_object* v_e_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_897_, v_inst_898_, v_toVar_899_, v_image_900_, v_e_901_);
return v___x_902_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_903_, lean_object* v_k_904_, uint8_t v_miss_905_, size_t v_i_906_){
_start:
{
size_t v___x_907_; uint8_t v___x_908_; 
v___x_907_ = lean_array_size(v_keys_903_);
v___x_908_ = lean_usize_dec_lt(v_i_906_, v___x_907_);
if (v___x_908_ == 0)
{
return v_miss_905_;
}
else
{
lean_object* v_key_909_; size_t v___x_910_; size_t v___x_911_; uint8_t v___x_912_; 
v_key_909_ = lean_array_uget_borrowed(v_keys_903_, v_i_906_);
v___x_910_ = lean_ptr_addr(v_k_904_);
v___x_911_ = lean_ptr_addr(v_key_909_);
v___x_912_ = lean_usize_dec_eq(v___x_910_, v___x_911_);
if (v___x_912_ == 0)
{
size_t v___x_913_; size_t v___x_914_; 
v___x_913_ = ((size_t)1ULL);
v___x_914_ = lean_usize_add(v_i_906_, v___x_913_);
v_i_906_ = v___x_914_;
goto _start;
}
else
{
return v___x_912_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_916_, lean_object* v_k_917_, lean_object* v_miss_918_, lean_object* v_i_919_){
_start:
{
uint8_t v_miss_boxed_920_; size_t v_i_boxed_921_; uint8_t v_res_922_; lean_object* v_r_923_; 
v_miss_boxed_920_ = lean_unbox(v_miss_918_);
v_i_boxed_921_ = lean_unbox_usize(v_i_919_);
lean_dec(v_i_919_);
v_res_922_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(v_keys_916_, v_k_917_, v_miss_boxed_920_, v_i_boxed_921_);
lean_dec_ref(v_k_917_);
lean_dec_ref(v_keys_916_);
v_r_923_ = lean_box(v_res_922_);
return v_r_923_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(lean_object* v_x_924_, size_t v_x_925_, lean_object* v_x_926_){
_start:
{
if (lean_ptr_tag(v_x_924_) == 0)
{
lean_object* v_es_927_; lean_object* v___x_928_; size_t v___x_929_; size_t v___x_930_; lean_object* v_j_931_; lean_object* v___x_932_; 
v_es_927_ = lean_ctor_get(v_x_924_, 0);
v___x_928_ = lean_box(2);
v___x_929_ = ((size_t)31ULL);
v___x_930_ = lean_usize_land(v_x_925_, v___x_929_);
v_j_931_ = lean_usize_to_nat(v___x_930_);
v___x_932_ = lean_array_get_borrowed(v___x_928_, v_es_927_, v_j_931_);
lean_dec(v_j_931_);
switch(lean_obj_tag(v___x_932_))
{
case 0:
{
lean_object* v_key_933_; size_t v___x_934_; size_t v___x_935_; uint8_t v___x_936_; 
v_key_933_ = lean_ctor_get(v___x_932_, 0);
v___x_934_ = lean_ptr_addr(v_x_926_);
v___x_935_ = lean_ptr_addr(v_key_933_);
v___x_936_ = lean_usize_dec_eq(v___x_934_, v___x_935_);
return v___x_936_;
}
case 1:
{
lean_object* v_node_937_; size_t v___x_938_; size_t v___x_939_; 
v_node_937_ = lean_ctor_get(v___x_932_, 0);
v___x_938_ = ((size_t)5ULL);
v___x_939_ = lean_usize_shift_right(v_x_925_, v___x_938_);
v_x_924_ = v_node_937_;
v_x_925_ = v___x_939_;
goto _start;
}
case 2:
{
uint8_t v___x_941_; 
v___x_941_ = 0;
return v___x_941_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_942_; uint8_t v___x_943_; size_t v_i_944_; uint8_t v___x_945_; 
v_ks_942_ = lean_ctor_get(v_x_924_, 0);
v___x_943_ = 0;
v_i_944_ = ((size_t)0ULL);
v___x_945_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(v_ks_942_, v_x_926_, v___x_943_, v_i_944_);
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg___boxed(lean_object* v_x_946_, lean_object* v_x_947_, lean_object* v_x_948_){
_start:
{
size_t v_x_26705__boxed_949_; uint8_t v_res_950_; lean_object* v_r_951_; 
v_x_26705__boxed_949_ = lean_unbox_usize(v_x_947_);
lean_dec(v_x_947_);
v_res_950_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(v_x_946_, v_x_26705__boxed_949_, v_x_948_);
lean_dec_ref(v_x_948_);
lean_dec_ref(v_x_946_);
v_r_951_ = lean_box(v_res_950_);
return v_r_951_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(lean_object* v_x_952_, lean_object* v_x_953_){
_start:
{
size_t v___x_954_; size_t v___x_955_; size_t v___x_956_; uint64_t v___x_957_; size_t v___x_958_; uint8_t v___x_959_; 
v___x_954_ = lean_ptr_addr(v_x_953_);
v___x_955_ = ((size_t)3ULL);
v___x_956_ = lean_usize_shift_right(v___x_954_, v___x_955_);
v___x_957_ = lean_usize_to_uint64(v___x_956_);
v___x_958_ = lean_uint64_to_usize(v___x_957_);
v___x_959_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(v_x_952_, v___x_958_, v_x_953_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg___boxed(lean_object* v_x_960_, lean_object* v_x_961_){
_start:
{
uint8_t v_res_962_; lean_object* v_r_963_; 
v_res_962_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_x_960_, v_x_961_);
lean_dec_ref(v_x_961_);
lean_dec_ref(v_x_960_);
v_r_963_ = lean_box(v_res_962_);
return v_r_963_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5(void){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_973_ = lean_box(0);
v___x_974_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4));
v___x_975_ = l_Lean_mkConst(v___x_974_, v___x_973_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(lean_object* v_e_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
lean_object* v___y_989_; lean_object* v_t_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v_e_1048_; lean_object* v___y_1049_; lean_object* v___y_1050_; lean_object* v___y_1051_; lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___x_1070_; 
lean_inc_ref(v_e_976_);
v___x_1070_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_976_, v___y_984_);
if (lean_ptr_tag(v___x_1070_) == 0)
{
lean_object* v_a_1071_; lean_object* v___x_1072_; uint8_t v___x_1073_; 
v_a_1071_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_a_1071_);
lean_dec_ref_known(v___x_1070_, 1);
v___x_1072_ = l_Lean_Expr_cleanupAnnotations(v_a_1071_);
lean_dec(v_a_1071_);
v___x_1073_ = l_Lean_Expr_isApp(v___x_1072_);
if (v___x_1073_ == 0)
{
lean_dec_ref(v___x_1072_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1074_; uint8_t v___x_1075_; 
v___x_1074_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1072_);
v___x_1075_ = l_Lean_Expr_isApp(v___x_1074_);
if (v___x_1075_ == 0)
{
lean_dec_ref(v___x_1074_);
lean_dec_ref(v___x_1072_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1076_; uint8_t v___x_1077_; 
v___x_1076_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1074_);
v___x_1077_ = l_Lean_Expr_isApp(v___x_1076_);
if (v___x_1077_ == 0)
{
lean_dec_ref(v___x_1076_);
lean_dec_ref(v___x_1074_);
lean_dec_ref(v___x_1072_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1078_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1076_);
v___x_1079_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1080_ = l_Lean_Expr_isConstOf(v___x_1078_, v___x_1079_);
if (v___x_1080_ == 0)
{
uint8_t v___x_1081_; 
v___x_1081_ = l_Lean_Expr_isApp(v___x_1078_);
if (v___x_1081_ == 0)
{
lean_dec_ref(v___x_1078_);
lean_dec_ref(v___x_1076_);
lean_dec_ref(v___x_1074_);
lean_dec_ref(v___x_1072_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1082_; uint8_t v___x_1083_; 
v___x_1082_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1078_);
lean_dec_ref(v___x_1078_);
v___x_1083_ = l_Lean_Expr_isApp(v___x_1082_);
if (v___x_1083_ == 0)
{
lean_dec_ref(v___x_1082_);
lean_dec_ref(v___x_1076_);
lean_dec_ref(v___x_1074_);
lean_dec_ref(v___x_1072_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1084_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1082_);
lean_dec_ref(v___x_1082_);
v___x_1085_ = l_Lean_Expr_isApp(v___x_1084_);
if (v___x_1085_ == 0)
{
lean_dec_ref(v___x_1084_);
lean_dec_ref(v___x_1076_);
lean_dec_ref(v___x_1074_);
lean_dec_ref(v___x_1072_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v_arg_1086_; lean_object* v_arg_1087_; lean_object* v_arg_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
v_arg_1086_ = lean_ctor_get(v___x_1072_, 1);
lean_inc_ref(v_arg_1086_);
lean_dec_ref(v___x_1072_);
v_arg_1087_ = lean_ctor_get(v___x_1074_, 1);
lean_inc_ref(v_arg_1087_);
lean_dec_ref(v___x_1074_);
v_arg_1088_ = lean_ctor_get(v___x_1076_, 1);
lean_inc_ref(v_arg_1088_);
lean_dec_ref(v___x_1076_);
v___x_1089_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1084_);
lean_dec_ref(v___x_1084_);
v___x_1090_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_1091_ = l_Lean_Expr_isConstOf(v___x_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; uint8_t v___x_1093_; 
v___x_1092_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_1093_ = l_Lean_Expr_isConstOf(v___x_1089_, v___x_1092_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; uint8_t v___x_1095_; 
v___x_1094_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_1095_ = l_Lean_Expr_isConstOf(v___x_1089_, v___x_1094_);
if (v___x_1095_ == 0)
{
lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1097_ = l_Lean_Expr_isConstOf(v___x_1089_, v___x_1096_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1098_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1099_ = l_Lean_Expr_isConstOf(v___x_1089_, v___x_1098_);
lean_dec_ref(v___x_1089_);
if (v___x_1099_ == 0)
{
lean_dec_ref(v_arg_1088_);
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1100_; 
v___x_1100_ = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_1088_, v___y_984_);
if (lean_ptr_tag(v___x_1100_) == 0)
{
lean_object* v_a_1101_; uint8_t v___x_1102_; 
v_a_1101_ = lean_ctor_get(v___x_1100_, 0);
lean_inc(v_a_1101_);
lean_dec_ref_known(v___x_1100_, 1);
v___x_1102_ = lean_unbox(v_a_1101_);
lean_dec(v_a_1101_);
if (v___x_1102_ == 0)
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1103_; 
lean_dec_ref(v_e_976_);
lean_inc_ref(v_arg_1087_);
v___x_1103_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1087_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1103_) == 0)
{
lean_object* v_a_1104_; lean_object* v_fst_1105_; lean_object* v_snd_1106_; lean_object* v___x_1107_; 
v_a_1104_ = lean_ctor_get(v___x_1103_, 0);
lean_inc(v_a_1104_);
lean_dec_ref_known(v___x_1103_, 1);
v_fst_1105_ = lean_ctor_get(v_a_1104_, 0);
lean_inc(v_fst_1105_);
v_snd_1106_ = lean_ctor_get(v_a_1104_, 1);
lean_inc(v_snd_1106_);
lean_dec(v_a_1104_);
lean_inc_ref(v_arg_1086_);
v___x_1107_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1086_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1107_) == 0)
{
lean_object* v_a_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1127_; 
v_a_1108_ = lean_ctor_get(v___x_1107_, 0);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1107_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1110_ = v___x_1107_;
v_isShared_1111_ = v_isSharedCheck_1127_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_a_1108_);
lean_dec(v___x_1107_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1127_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v_fst_1112_; lean_object* v_snd_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1126_; 
v_fst_1112_ = lean_ctor_get(v_a_1108_, 0);
v_snd_1113_ = lean_ctor_get(v_a_1108_, 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_a_1108_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1115_ = v_a_1108_;
v_isShared_1116_ = v_isSharedCheck_1126_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_snd_1113_);
lean_inc(v_fst_1112_);
lean_dec(v_a_1108_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1126_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1117_; lean_object* v_h_1118_; lean_object* v___x_1119_; lean_object* v___x_1121_; 
v___x_1117_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2);
lean_inc(v_fst_1112_);
lean_inc(v_fst_1105_);
v_h_1118_ = l_Lean_mkApp6(v___x_1117_, v_arg_1087_, v_arg_1086_, v_fst_1105_, v_fst_1112_, v_snd_1106_, v_snd_1113_);
v___x_1119_ = l_Lean_mkIntAdd(v_fst_1105_, v_fst_1112_);
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 1, v_h_1118_);
lean_ctor_set(v___x_1115_, 0, v___x_1119_);
v___x_1121_ = v___x_1115_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1119_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_h_1118_);
v___x_1121_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
lean_object* v___x_1123_; 
if (v_isShared_1111_ == 0)
{
lean_ctor_set(v___x_1110_, 0, v___x_1121_);
v___x_1123_ = v___x_1110_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1124_; 
v_reuseFailAlloc_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1124_, 0, v___x_1121_);
v___x_1123_ = v_reuseFailAlloc_1124_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
return v___x_1123_;
}
}
}
}
}
else
{
lean_dec(v_snd_1106_);
lean_dec(v_fst_1105_);
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
return v___x_1107_;
}
}
else
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
return v___x_1103_;
}
}
}
else
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1135_; 
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
v_a_1128_ = lean_ctor_get(v___x_1100_, 0);
v_isSharedCheck_1135_ = !lean_is_exclusive(v___x_1100_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1130_ = v___x_1100_;
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v___x_1100_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
lean_object* v___x_1133_; 
if (v_isShared_1131_ == 0)
{
v___x_1133_ = v___x_1130_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_a_1128_);
v___x_1133_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
return v___x_1133_;
}
}
}
}
}
else
{
lean_object* v___x_1136_; 
lean_dec_ref(v___x_1089_);
v___x_1136_ = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_arg_1088_, v___y_984_);
if (lean_ptr_tag(v___x_1136_) == 0)
{
lean_object* v_a_1137_; uint8_t v___x_1138_; 
v_a_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_a_1137_);
lean_dec_ref_known(v___x_1136_, 1);
v___x_1138_ = lean_unbox(v_a_1137_);
lean_dec(v_a_1137_);
if (v___x_1138_ == 0)
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1139_; 
lean_dec_ref(v_e_976_);
lean_inc_ref(v_arg_1087_);
v___x_1139_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1087_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1139_) == 0)
{
lean_object* v_a_1140_; lean_object* v_fst_1141_; lean_object* v_snd_1142_; lean_object* v___x_1143_; 
v_a_1140_ = lean_ctor_get(v___x_1139_, 0);
lean_inc(v_a_1140_);
lean_dec_ref_known(v___x_1139_, 1);
v_fst_1141_ = lean_ctor_get(v_a_1140_, 0);
lean_inc(v_fst_1141_);
v_snd_1142_ = lean_ctor_get(v_a_1140_, 1);
lean_inc(v_snd_1142_);
lean_dec(v_a_1140_);
lean_inc_ref(v_arg_1086_);
v___x_1143_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1086_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1163_; 
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1146_ = v___x_1143_;
v_isShared_1147_ = v_isSharedCheck_1163_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1143_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1163_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v_fst_1148_; lean_object* v_snd_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1162_; 
v_fst_1148_ = lean_ctor_get(v_a_1144_, 0);
v_snd_1149_ = lean_ctor_get(v_a_1144_, 1);
v_isSharedCheck_1162_ = !lean_is_exclusive(v_a_1144_);
if (v_isSharedCheck_1162_ == 0)
{
v___x_1151_ = v_a_1144_;
v_isShared_1152_ = v_isSharedCheck_1162_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_snd_1149_);
lean_inc(v_fst_1148_);
lean_dec(v_a_1144_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1162_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___x_1153_; lean_object* v_h_1154_; lean_object* v___x_1155_; lean_object* v___x_1157_; 
v___x_1153_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2);
lean_inc(v_fst_1148_);
lean_inc(v_fst_1141_);
v_h_1154_ = l_Lean_mkApp6(v___x_1153_, v_arg_1087_, v_arg_1086_, v_fst_1141_, v_fst_1148_, v_snd_1142_, v_snd_1149_);
v___x_1155_ = l_Lean_mkIntMul(v_fst_1141_, v_fst_1148_);
if (v_isShared_1152_ == 0)
{
lean_ctor_set(v___x_1151_, 1, v_h_1154_);
lean_ctor_set(v___x_1151_, 0, v___x_1155_);
v___x_1157_ = v___x_1151_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v___x_1155_);
lean_ctor_set(v_reuseFailAlloc_1161_, 1, v_h_1154_);
v___x_1157_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
lean_object* v___x_1159_; 
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 0, v___x_1157_);
v___x_1159_ = v___x_1146_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v___x_1157_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
}
else
{
lean_dec(v_snd_1142_);
lean_dec(v_fst_1141_);
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
return v___x_1143_;
}
}
else
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
return v___x_1139_;
}
}
}
else
{
lean_object* v_a_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
v_a_1164_ = lean_ctor_get(v___x_1136_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___x_1136_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1166_ = v___x_1136_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_a_1164_);
lean_dec(v___x_1136_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_a_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
else
{
lean_object* v___x_1172_; 
lean_dec_ref(v___x_1089_);
v___x_1172_ = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_arg_1088_, v___y_984_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; uint8_t v___x_1174_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_a_1173_);
lean_dec_ref_known(v___x_1172_, 1);
v___x_1174_ = lean_unbox(v_a_1173_);
lean_dec(v_a_1173_);
if (v___x_1174_ == 0)
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1175_; 
lean_inc_ref(v_arg_1087_);
v___x_1175_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1087_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1175_) == 0)
{
lean_object* v_a_1176_; lean_object* v_fst_1177_; lean_object* v_snd_1178_; lean_object* v___x_1179_; 
v_a_1176_ = lean_ctor_get(v___x_1175_, 0);
lean_inc(v_a_1176_);
lean_dec_ref_known(v___x_1175_, 1);
v_fst_1177_ = lean_ctor_get(v_a_1176_, 0);
lean_inc(v_fst_1177_);
v_snd_1178_ = lean_ctor_get(v_a_1176_, 1);
lean_inc(v_snd_1178_);
lean_dec(v_a_1176_);
lean_inc_ref(v_arg_1086_);
v___x_1179_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1086_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1179_) == 0)
{
lean_object* v_a_1180_; lean_object* v_fst_1181_; lean_object* v_snd_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1209_; 
v_a_1180_ = lean_ctor_get(v___x_1179_, 0);
lean_inc(v_a_1180_);
lean_dec_ref_known(v___x_1179_, 1);
v_fst_1181_ = lean_ctor_get(v_a_1180_, 0);
v_snd_1182_ = lean_ctor_get(v_a_1180_, 1);
v_isSharedCheck_1209_ = !lean_is_exclusive(v_a_1180_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1184_ = v_a_1180_;
v_isShared_1185_ = v_isSharedCheck_1209_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_snd_1182_);
lean_inc(v_fst_1181_);
lean_dec(v_a_1180_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1209_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1186_; lean_object* v_h_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1186_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2);
lean_inc(v_fst_1181_);
lean_inc(v_fst_1177_);
v_h_1187_ = l_Lean_mkApp6(v___x_1186_, v_arg_1087_, v_arg_1086_, v_fst_1177_, v_fst_1181_, v_snd_1178_, v_snd_1182_);
v___x_1188_ = l_Lean_mkIntDiv(v_fst_1177_, v_fst_1181_);
v___x_1189_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_976_, v___x_1188_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
lean_dec_ref(v_e_976_);
if (lean_ptr_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1200_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1200_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1200_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 1, v_h_1187_);
lean_ctor_set(v___x_1184_, 0, v_a_1190_);
v___x_1195_ = v___x_1184_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1190_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_h_1187_);
v___x_1195_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
lean_object* v___x_1197_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 0, v___x_1195_);
v___x_1197_ = v___x_1192_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1195_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
else
{
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1208_; 
lean_dec_ref(v_h_1187_);
lean_del_object(v___x_1184_);
v_a_1201_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1203_ = v___x_1189_;
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v___x_1189_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
}
}
else
{
lean_dec(v_snd_1178_);
lean_dec(v_fst_1177_);
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
return v___x_1179_;
}
}
else
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
return v___x_1175_;
}
}
}
else
{
lean_object* v_a_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1217_; 
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
v_a_1210_ = lean_ctor_get(v___x_1172_, 0);
v_isSharedCheck_1217_ = !lean_is_exclusive(v___x_1172_);
if (v_isSharedCheck_1217_ == 0)
{
v___x_1212_ = v___x_1172_;
v_isShared_1213_ = v_isSharedCheck_1217_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_a_1210_);
lean_dec(v___x_1172_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1217_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1215_; 
if (v_isShared_1213_ == 0)
{
v___x_1215_ = v___x_1212_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v_a_1210_);
v___x_1215_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
return v___x_1215_;
}
}
}
}
}
else
{
lean_object* v___x_1218_; 
lean_dec_ref(v___x_1089_);
v___x_1218_ = l_Lean_Meta_Structural_isInstHModNat___redArg(v_arg_1088_, v___y_984_);
if (lean_ptr_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; uint8_t v___x_1220_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_a_1219_);
lean_dec_ref_known(v___x_1218_, 1);
v___x_1220_ = lean_unbox(v_a_1219_);
lean_dec(v_a_1219_);
if (v___x_1220_ == 0)
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1221_; 
lean_inc_ref(v_arg_1087_);
v___x_1221_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1087_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1221_) == 0)
{
lean_object* v_a_1222_; lean_object* v_fst_1223_; lean_object* v_snd_1224_; lean_object* v___x_1225_; 
v_a_1222_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_a_1222_);
lean_dec_ref_known(v___x_1221_, 1);
v_fst_1223_ = lean_ctor_get(v_a_1222_, 0);
lean_inc(v_fst_1223_);
v_snd_1224_ = lean_ctor_get(v_a_1222_, 1);
lean_inc(v_snd_1224_);
lean_dec(v_a_1222_);
lean_inc_ref(v_arg_1086_);
v___x_1225_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1086_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1225_) == 0)
{
lean_object* v_a_1226_; lean_object* v_fst_1227_; lean_object* v_snd_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1255_; 
v_a_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_a_1226_);
lean_dec_ref_known(v___x_1225_, 1);
v_fst_1227_ = lean_ctor_get(v_a_1226_, 0);
v_snd_1228_ = lean_ctor_get(v_a_1226_, 1);
v_isSharedCheck_1255_ = !lean_is_exclusive(v_a_1226_);
if (v_isSharedCheck_1255_ == 0)
{
v___x_1230_ = v_a_1226_;
v_isShared_1231_ = v_isSharedCheck_1255_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_snd_1228_);
lean_inc(v_fst_1227_);
lean_dec(v_a_1226_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1255_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1232_; lean_object* v_h_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1232_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2);
lean_inc(v_fst_1227_);
lean_inc(v_fst_1223_);
v_h_1233_ = l_Lean_mkApp6(v___x_1232_, v_arg_1087_, v_arg_1086_, v_fst_1223_, v_fst_1227_, v_snd_1224_, v_snd_1228_);
v___x_1234_ = l_Lean_mkIntMod(v_fst_1223_, v_fst_1227_);
v___x_1235_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_976_, v___x_1234_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
lean_dec_ref(v_e_976_);
if (lean_ptr_tag(v___x_1235_) == 0)
{
lean_object* v_a_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1246_; 
v_a_1236_ = lean_ctor_get(v___x_1235_, 0);
v_isSharedCheck_1246_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1238_ = v___x_1235_;
v_isShared_1239_ = v_isSharedCheck_1246_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_a_1236_);
lean_dec(v___x_1235_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1246_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
lean_object* v___x_1241_; 
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v_h_1233_);
lean_ctor_set(v___x_1230_, 0, v_a_1236_);
v___x_1241_ = v___x_1230_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_a_1236_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_h_1233_);
v___x_1241_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
lean_object* v___x_1243_; 
if (v_isShared_1239_ == 0)
{
lean_ctor_set(v___x_1238_, 0, v___x_1241_);
v___x_1243_ = v___x_1238_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v___x_1241_);
v___x_1243_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
return v___x_1243_;
}
}
}
}
else
{
lean_object* v_a_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1254_; 
lean_dec_ref(v_h_1233_);
lean_del_object(v___x_1230_);
v_a_1247_ = lean_ctor_get(v___x_1235_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1249_ = v___x_1235_;
v_isShared_1250_ = v_isSharedCheck_1254_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_a_1247_);
lean_dec(v___x_1235_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1254_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
lean_object* v___x_1252_; 
if (v_isShared_1250_ == 0)
{
v___x_1252_ = v___x_1249_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_a_1247_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
return v___x_1252_;
}
}
}
}
}
else
{
lean_dec(v_snd_1224_);
lean_dec(v_fst_1223_);
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
return v___x_1225_;
}
}
else
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
return v___x_1221_;
}
}
}
else
{
lean_object* v_a_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1263_; 
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
v_a_1256_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1258_ = v___x_1218_;
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_a_1256_);
lean_dec(v___x_1218_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1261_; 
if (v_isShared_1259_ == 0)
{
v___x_1261_ = v___x_1258_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v_a_1256_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
}
}
}
else
{
lean_object* v___x_1264_; 
lean_dec_ref(v___x_1089_);
v___x_1264_ = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_arg_1088_, v___y_984_);
if (lean_ptr_tag(v___x_1264_) == 0)
{
lean_object* v_a_1265_; uint8_t v___x_1266_; 
v_a_1265_ = lean_ctor_get(v___x_1264_, 0);
lean_inc(v_a_1265_);
lean_dec_ref_known(v___x_1264_, 1);
v___x_1266_ = lean_unbox(v_a_1265_);
lean_dec(v_a_1265_);
if (v___x_1266_ == 0)
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1267_; 
lean_inc_ref(v_arg_1087_);
v___x_1267_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_1087_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1267_) == 0)
{
lean_object* v_a_1268_; lean_object* v_fst_1269_; lean_object* v_snd_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1297_; 
v_a_1268_ = lean_ctor_get(v___x_1267_, 0);
lean_inc(v_a_1268_);
lean_dec_ref_known(v___x_1267_, 1);
v_fst_1269_ = lean_ctor_get(v_a_1268_, 0);
v_snd_1270_ = lean_ctor_get(v_a_1268_, 1);
v_isSharedCheck_1297_ = !lean_is_exclusive(v_a_1268_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1272_ = v_a_1268_;
v_isShared_1273_ = v_isSharedCheck_1297_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_snd_1270_);
lean_inc(v_fst_1269_);
lean_dec(v_a_1268_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1297_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1274_; lean_object* v_h_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1274_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2);
lean_inc(v_fst_1269_);
lean_inc_ref(v_arg_1086_);
v_h_1275_ = l_Lean_mkApp4(v___x_1274_, v_arg_1087_, v_arg_1086_, v_fst_1269_, v_snd_1270_);
v___x_1276_ = l_Lean_mkIntPowNat(v_fst_1269_, v_arg_1086_);
v___x_1277_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_976_, v___x_1276_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
lean_dec_ref(v_e_976_);
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1288_; 
v_a_1278_ = lean_ctor_get(v___x_1277_, 0);
v_isSharedCheck_1288_ = !lean_is_exclusive(v___x_1277_);
if (v_isSharedCheck_1288_ == 0)
{
v___x_1280_ = v___x_1277_;
v_isShared_1281_ = v_isSharedCheck_1288_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_dec(v___x_1277_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1288_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 1, v_h_1275_);
lean_ctor_set(v___x_1272_, 0, v_a_1278_);
v___x_1283_ = v___x_1272_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v_a_1278_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v_h_1275_);
v___x_1283_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_object* v___x_1285_; 
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 0, v___x_1283_);
v___x_1285_ = v___x_1280_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___x_1283_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
}
}
else
{
lean_object* v_a_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1296_; 
lean_dec_ref(v_h_1275_);
lean_del_object(v___x_1272_);
v_a_1289_ = lean_ctor_get(v___x_1277_, 0);
v_isSharedCheck_1296_ = !lean_is_exclusive(v___x_1277_);
if (v_isSharedCheck_1296_ == 0)
{
v___x_1291_ = v___x_1277_;
v_isShared_1292_ = v_isSharedCheck_1296_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_a_1289_);
lean_dec(v___x_1277_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1296_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1294_; 
if (v_isShared_1292_ == 0)
{
v___x_1294_ = v___x_1291_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v_a_1289_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
return v___x_1294_;
}
}
}
}
}
else
{
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
return v___x_1267_;
}
}
}
else
{
lean_object* v_a_1298_; lean_object* v___x_1300_; uint8_t v_isShared_1301_; uint8_t v_isSharedCheck_1305_; 
lean_dec_ref(v_arg_1087_);
lean_dec_ref(v_arg_1086_);
lean_dec_ref(v_e_976_);
v_a_1298_ = lean_ctor_get(v___x_1264_, 0);
v_isSharedCheck_1305_ = !lean_is_exclusive(v___x_1264_);
if (v_isSharedCheck_1305_ == 0)
{
v___x_1300_ = v___x_1264_;
v_isShared_1301_ = v_isSharedCheck_1305_;
goto v_resetjp_1299_;
}
else
{
lean_inc(v_a_1298_);
lean_dec(v___x_1264_);
v___x_1300_ = lean_box(0);
v_isShared_1301_ = v_isSharedCheck_1305_;
goto v_resetjp_1299_;
}
v_resetjp_1299_:
{
lean_object* v___x_1303_; 
if (v_isShared_1301_ == 0)
{
v___x_1303_ = v___x_1300_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_a_1298_);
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
}
}
else
{
lean_object* v___x_1306_; 
lean_dec_ref(v___x_1078_);
lean_dec_ref(v___x_1076_);
lean_dec_ref(v___x_1074_);
lean_dec_ref(v___x_1072_);
v___x_1306_ = l_Lean_Meta_getNatValue_x3f(v_e_976_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_1306_) == 0)
{
lean_object* v_a_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1320_; 
v_a_1307_ = lean_ctor_get(v___x_1306_, 0);
v_isSharedCheck_1320_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1320_ == 0)
{
v___x_1309_ = v___x_1306_;
v_isShared_1310_ = v_isSharedCheck_1320_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_a_1307_);
lean_dec(v___x_1306_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1320_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
if (lean_obj_tag(v_a_1307_) == 1)
{
lean_object* v_val_1311_; lean_object* v___x_1312_; lean_object* v_h_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1318_; 
v_val_1311_ = lean_ctor_get(v_a_1307_, 0);
lean_inc(v_val_1311_);
lean_dec_ref_known(v_a_1307_, 1);
v___x_1312_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4);
v_h_1313_ = l_Lean_Expr_app___override(v___x_1312_, v_e_976_);
v___x_1314_ = lean_nat_to_int(v_val_1311_);
v___x_1315_ = l_Lean_mkIntLit(v___x_1314_);
lean_dec(v___x_1314_);
v___x_1316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
lean_ctor_set(v___x_1316_, 1, v_h_1313_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v___x_1316_);
v___x_1318_ = v___x_1309_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v___x_1316_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
else
{
lean_del_object(v___x_1309_);
lean_dec(v_a_1307_);
v_e_1048_ = v_e_976_;
v___y_1049_ = v___y_977_;
v___y_1050_ = v___y_978_;
v___y_1051_ = v___y_979_;
v___y_1052_ = v___y_980_;
v___y_1053_ = v___y_981_;
v___y_1054_ = v___y_982_;
v___y_1055_ = v___y_983_;
v___y_1056_ = v___y_984_;
v___y_1057_ = v___y_985_;
v___y_1058_ = v___y_986_;
goto v___jp_1047_;
}
}
}
else
{
lean_object* v_a_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1328_; 
lean_dec_ref(v_e_976_);
v_a_1321_ = lean_ctor_get(v___x_1306_, 0);
v_isSharedCheck_1328_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1328_ == 0)
{
v___x_1323_ = v___x_1306_;
v_isShared_1324_ = v_isSharedCheck_1328_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_a_1321_);
lean_dec(v___x_1306_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1328_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___x_1326_; 
if (v_isShared_1324_ == 0)
{
v___x_1326_ = v___x_1323_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_a_1321_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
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
lean_object* v_a_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1336_; 
lean_dec_ref(v_e_976_);
v_a_1329_ = lean_ctor_get(v___x_1070_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v___x_1070_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1331_ = v___x_1070_;
v_isShared_1332_ = v_isSharedCheck_1336_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_a_1329_);
lean_dec(v___x_1070_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1336_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1334_; 
if (v_isShared_1332_ == 0)
{
v___x_1334_ = v___x_1331_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v_a_1329_);
v___x_1334_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
return v___x_1334_;
}
}
}
v___jp_988_:
{
lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_1001_ = l_Lean_Expr_cleanupAnnotations(v_t_990_);
lean_dec_ref(v_t_990_);
v___x_1002_ = l_Lean_Expr_isApp(v___x_1001_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; 
lean_dec_ref(v___x_1001_);
v___x_1003_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_989_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
return v___x_1003_;
}
else
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1001_);
v___x_1005_ = l_Lean_Expr_isApp(v___x_1004_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_dec_ref(v___x_1004_);
lean_dec_ref(v___x_1001_);
v___x_1006_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_989_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
return v___x_1006_;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; 
v___x_1007_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1004_);
v___x_1008_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2));
v___x_1009_ = l_Lean_Expr_isConstOf(v___x_1007_, v___x_1008_);
lean_dec_ref(v___x_1007_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; 
lean_dec_ref(v___x_1004_);
lean_dec_ref(v___x_1001_);
v___x_1010_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_989_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
return v___x_1010_;
}
else
{
lean_object* v_arg_1011_; lean_object* v_arg_1012_; lean_object* v___x_1013_; 
v_arg_1011_ = lean_ctor_get(v___x_1001_, 1);
lean_inc_ref(v_arg_1011_);
lean_dec_ref(v___x_1001_);
v_arg_1012_ = lean_ctor_get(v___x_1004_, 1);
lean_inc_ref(v_arg_1012_);
lean_dec_ref(v___x_1004_);
v___x_1013_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v___y_991_, v___y_999_);
if (lean_ptr_tag(v___x_1013_) == 0)
{
lean_object* v_a_1014_; lean_object* v_natToIntMap_1015_; uint8_t v___x_1016_; lean_object* v___x_1017_; 
v_a_1014_ = lean_ctor_get(v___x_1013_, 0);
lean_inc(v_a_1014_);
lean_dec_ref_known(v___x_1013_, 1);
v_natToIntMap_1015_ = lean_ctor_get(v_a_1014_, 3);
lean_inc_ref(v_natToIntMap_1015_);
lean_dec(v_a_1014_);
v___x_1016_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_natToIntMap_1015_, v___y_989_);
lean_dec_ref(v_natToIntMap_1015_);
v___x_1017_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_989_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
if (v___x_1016_ == 0)
{
lean_object* v_a_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 0);
lean_inc(v_a_1018_);
lean_dec_ref_known(v___x_1017_, 1);
v___x_1019_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5);
v___x_1020_ = l_Lean_mkAppB(v___x_1019_, v_arg_1012_, v_arg_1011_);
v___x_1021_ = lean_unsigned_to_nat(0u);
v___x_1022_ = l_Lean_Meta_Grind_pushNewFact(v___x_1020_, v___x_1021_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
if (lean_ptr_tag(v___x_1022_) == 0)
{
lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1029_; 
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1029_ == 0)
{
lean_object* v_unused_1030_; 
v_unused_1030_ = lean_ctor_get(v___x_1022_, 0);
lean_dec(v_unused_1030_);
v___x_1024_ = v___x_1022_;
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
else
{
lean_dec(v___x_1022_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1027_; 
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v_a_1018_);
v___x_1027_ = v___x_1024_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_a_1018_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
}
else
{
lean_object* v_a_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1038_; 
lean_dec(v_a_1018_);
v_a_1031_ = lean_ctor_get(v___x_1022_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1033_ = v___x_1022_;
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_a_1031_);
lean_dec(v___x_1022_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1036_; 
if (v_isShared_1034_ == 0)
{
v___x_1036_ = v___x_1033_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v_a_1031_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
}
else
{
lean_dec_ref(v_arg_1012_);
lean_dec_ref(v_arg_1011_);
return v___x_1017_;
}
}
else
{
lean_dec_ref(v_arg_1012_);
lean_dec_ref(v_arg_1011_);
return v___x_1017_;
}
}
else
{
lean_object* v_a_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1046_; 
lean_dec_ref(v_arg_1012_);
lean_dec_ref(v_arg_1011_);
lean_dec_ref(v___y_989_);
v_a_1039_ = lean_ctor_get(v___x_1013_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_1013_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1041_ = v___x_1013_;
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_a_1039_);
lean_dec(v___x_1013_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
if (v_isShared_1042_ == 0)
{
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_a_1039_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
return v___x_1044_;
}
}
}
}
}
}
}
v___jp_1047_:
{
uint8_t v___x_1059_; 
v___x_1059_ = l_Lean_Expr_hasExprMVar(v_e_1048_);
if (v___x_1059_ == 0)
{
lean_inc_ref(v_e_1048_);
v___y_989_ = v_e_1048_;
v_t_990_ = v_e_1048_;
v___y_991_ = v___y_1049_;
v___y_992_ = v___y_1050_;
v___y_993_ = v___y_1051_;
v___y_994_ = v___y_1052_;
v___y_995_ = v___y_1053_;
v___y_996_ = v___y_1054_;
v___y_997_ = v___y_1055_;
v___y_998_ = v___y_1056_;
v___y_999_ = v___y_1057_;
v___y_1000_ = v___y_1058_;
goto v___jp_988_;
}
else
{
lean_object* v___x_1060_; 
lean_inc_ref(v_e_1048_);
v___x_1060_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1048_, v___y_1056_);
if (lean_ptr_tag(v___x_1060_) == 0)
{
lean_object* v_a_1061_; 
v_a_1061_ = lean_ctor_get(v___x_1060_, 0);
lean_inc(v_a_1061_);
lean_dec_ref_known(v___x_1060_, 1);
v___y_989_ = v_e_1048_;
v_t_990_ = v_a_1061_;
v___y_991_ = v___y_1049_;
v___y_992_ = v___y_1050_;
v___y_993_ = v___y_1051_;
v___y_994_ = v___y_1052_;
v___y_995_ = v___y_1053_;
v___y_996_ = v___y_1054_;
v___y_997_ = v___y_1055_;
v___y_998_ = v___y_1056_;
v___y_999_ = v___y_1057_;
v___y_1000_ = v___y_1058_;
goto v___jp_988_;
}
else
{
lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1069_; 
lean_dec_ref(v_e_1048_);
v_a_1062_ = lean_ctor_get(v___x_1060_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_1060_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1064_ = v___x_1060_;
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_dec(v___x_1060_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1065_ == 0)
{
v___x_1067_ = v___x_1064_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_a_1062_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___boxed(lean_object* v_e_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_e_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec(v___y_1338_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_){
_start:
{
lean_object* v___x_1362_; 
v___x_1362_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; lean_object* v_fst_1364_; lean_object* v_snd_1365_; lean_object* v___x_1367_; uint8_t v_isShared_1368_; uint8_t v_isSharedCheck_1389_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_a_1363_);
lean_dec_ref_known(v___x_1362_, 1);
v_fst_1364_ = lean_ctor_get(v_a_1363_, 0);
v_snd_1365_ = lean_ctor_get(v_a_1363_, 1);
v_isSharedCheck_1389_ = !lean_is_exclusive(v_a_1363_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1367_ = v_a_1363_;
v_isShared_1368_ = v_isSharedCheck_1389_;
goto v_resetjp_1366_;
}
else
{
lean_inc(v_snd_1365_);
lean_inc(v_fst_1364_);
lean_dec(v_a_1363_);
v___x_1367_ = lean_box(0);
v_isShared_1368_ = v_isSharedCheck_1389_;
goto v_resetjp_1366_;
}
v_resetjp_1366_:
{
lean_object* v___x_1369_; 
v___x_1369_ = l_Lean_Meta_Sym_shareCommon(v_fst_1364_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_);
if (lean_ptr_tag(v___x_1369_) == 0)
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1380_; 
v_a_1370_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1372_ = v___x_1369_;
v_isShared_1373_ = v_isSharedCheck_1380_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1369_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1380_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1375_; 
if (v_isShared_1368_ == 0)
{
lean_ctor_set(v___x_1367_, 0, v_a_1370_);
v___x_1375_ = v___x_1367_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_a_1370_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_snd_1365_);
v___x_1375_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
lean_object* v___x_1377_; 
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 0, v___x_1375_);
v___x_1377_ = v___x_1372_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1375_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
return v___x_1377_;
}
}
}
}
else
{
lean_object* v_a_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1388_; 
lean_del_object(v___x_1367_);
lean_dec(v_snd_1365_);
v_a_1381_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1383_ = v___x_1369_;
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_a_1381_);
lean_dec(v___x_1369_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1388_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v___x_1386_; 
if (v_isShared_1384_ == 0)
{
v___x_1386_ = v___x_1383_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v_a_1381_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
}
}
else
{
return v___x_1362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt___boxed(lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_);
lean_dec(v_a_1400_);
lean_dec_ref(v_a_1399_);
lean_dec(v_a_1398_);
lean_dec_ref(v_a_1397_);
lean_dec(v_a_1396_);
lean_dec_ref(v_a_1395_);
lean_dec(v_a_1394_);
lean_dec_ref(v_a_1393_);
lean_dec(v_a_1392_);
lean_dec(v_a_1391_);
return v_res_1402_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0(lean_object* v_00_u03b2_1403_, lean_object* v_x_1404_, lean_object* v_x_1405_){
_start:
{
uint8_t v___x_1406_; 
v___x_1406_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_x_1404_, v_x_1405_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___boxed(lean_object* v_00_u03b2_1407_, lean_object* v_x_1408_, lean_object* v_x_1409_){
_start:
{
uint8_t v_res_1410_; lean_object* v_r_1411_; 
v_res_1410_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0(v_00_u03b2_1407_, v_x_1408_, v_x_1409_);
lean_dec_ref(v_x_1409_);
lean_dec_ref(v_x_1408_);
v_r_1411_ = lean_box(v_res_1410_);
return v_r_1411_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1_spec__2(lean_object* v_a_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = lean_nat_to_int(v_a_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0(lean_object* v_00_u03b2_1414_, lean_object* v_x_1415_, size_t v_x_1416_, lean_object* v_x_1417_){
_start:
{
uint8_t v___x_1418_; 
v___x_1418_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(v_x_1415_, v_x_1416_, v_x_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1419_, lean_object* v_x_1420_, lean_object* v_x_1421_, lean_object* v_x_1422_){
_start:
{
size_t v_x_27692__boxed_1423_; uint8_t v_res_1424_; lean_object* v_r_1425_; 
v_x_27692__boxed_1423_ = lean_unbox_usize(v_x_1421_);
lean_dec(v_x_1421_);
v_res_1424_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0(v_00_u03b2_1419_, v_x_1420_, v_x_27692__boxed_1423_, v_x_1422_);
lean_dec_ref(v_x_1422_);
lean_dec_ref(v_x_1420_);
v_r_1425_ = lean_box(v_res_1424_);
return v_r_1425_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1426_, lean_object* v_keys_1427_, lean_object* v_vals_1428_, lean_object* v_heq_1429_, lean_object* v_k_1430_, uint8_t v_miss_1431_, size_t v_i_1432_){
_start:
{
uint8_t v___x_1433_; 
v___x_1433_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(v_keys_1427_, v_k_1430_, v_miss_1431_, v_i_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1434_, lean_object* v_keys_1435_, lean_object* v_vals_1436_, lean_object* v_heq_1437_, lean_object* v_k_1438_, lean_object* v_miss_1439_, lean_object* v_i_1440_){
_start:
{
uint8_t v_miss_boxed_1441_; size_t v_i_boxed_1442_; uint8_t v_res_1443_; lean_object* v_r_1444_; 
v_miss_boxed_1441_ = lean_unbox(v_miss_1439_);
v_i_boxed_1442_ = lean_unbox_usize(v_i_1440_);
lean_dec(v_i_1440_);
v_res_1443_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1(v_00_u03b2_1434_, v_keys_1435_, v_vals_1436_, v_heq_1437_, v_k_1438_, v_miss_boxed_1441_, v_i_boxed_1442_);
lean_dec_ref(v_k_1438_);
lean_dec_ref(v_vals_1436_);
lean_dec_ref(v_keys_1435_);
v_r_1444_ = lean_box(v_res_1443_);
return v_r_1444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(lean_object* v_e_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_e_1452_; lean_object* v___x_1456_; 
lean_inc_ref(v_e_1445_);
v___x_1456_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1445_, v___y_1447_);
if (lean_ptr_tag(v___x_1456_) == 0)
{
lean_object* v_a_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v_a_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc(v_a_1457_);
lean_dec_ref_known(v___x_1456_, 1);
v___x_1458_ = l_Lean_Expr_cleanupAnnotations(v_a_1457_);
lean_dec(v_a_1457_);
v___x_1459_ = l_Lean_Expr_isApp(v___x_1458_);
if (v___x_1459_ == 0)
{
lean_dec_ref(v___x_1458_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1460_; uint8_t v___x_1461_; 
v___x_1460_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1458_);
v___x_1461_ = l_Lean_Expr_isApp(v___x_1460_);
if (v___x_1461_ == 0)
{
lean_dec_ref(v___x_1460_);
lean_dec_ref(v___x_1458_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1462_; uint8_t v___x_1463_; 
v___x_1462_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1460_);
v___x_1463_ = l_Lean_Expr_isApp(v___x_1462_);
if (v___x_1463_ == 0)
{
lean_dec_ref(v___x_1462_);
lean_dec_ref(v___x_1460_);
lean_dec_ref(v___x_1458_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; 
v___x_1464_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1462_);
v___x_1465_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1466_ = l_Lean_Expr_isConstOf(v___x_1464_, v___x_1465_);
if (v___x_1466_ == 0)
{
uint8_t v___x_1467_; 
v___x_1467_ = l_Lean_Expr_isApp(v___x_1464_);
if (v___x_1467_ == 0)
{
lean_dec_ref(v___x_1464_);
lean_dec_ref(v___x_1462_);
lean_dec_ref(v___x_1460_);
lean_dec_ref(v___x_1458_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1468_; uint8_t v___x_1469_; 
v___x_1468_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1464_);
lean_dec_ref(v___x_1464_);
v___x_1469_ = l_Lean_Expr_isApp(v___x_1468_);
if (v___x_1469_ == 0)
{
lean_dec_ref(v___x_1468_);
lean_dec_ref(v___x_1462_);
lean_dec_ref(v___x_1460_);
lean_dec_ref(v___x_1458_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1470_; uint8_t v___x_1471_; 
v___x_1470_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1468_);
lean_dec_ref(v___x_1468_);
v___x_1471_ = l_Lean_Expr_isApp(v___x_1470_);
if (v___x_1471_ == 0)
{
lean_dec_ref(v___x_1470_);
lean_dec_ref(v___x_1462_);
lean_dec_ref(v___x_1460_);
lean_dec_ref(v___x_1458_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v_arg_1472_; lean_object* v_arg_1473_; lean_object* v_arg_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; uint8_t v___x_1477_; 
v_arg_1472_ = lean_ctor_get(v___x_1458_, 1);
lean_inc_ref(v_arg_1472_);
lean_dec_ref(v___x_1458_);
v_arg_1473_ = lean_ctor_get(v___x_1460_, 1);
lean_inc_ref(v_arg_1473_);
lean_dec_ref(v___x_1460_);
v_arg_1474_ = lean_ctor_get(v___x_1462_, 1);
lean_inc_ref(v_arg_1474_);
lean_dec_ref(v___x_1462_);
v___x_1475_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1470_);
lean_dec_ref(v___x_1470_);
v___x_1476_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_1477_ = l_Lean_Expr_isConstOf(v___x_1475_, v___x_1476_);
if (v___x_1477_ == 0)
{
lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___x_1478_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_1479_ = l_Lean_Expr_isConstOf(v___x_1475_, v___x_1478_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1480_; uint8_t v___x_1481_; 
v___x_1480_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_1481_ = l_Lean_Expr_isConstOf(v___x_1475_, v___x_1480_);
if (v___x_1481_ == 0)
{
lean_object* v___x_1482_; uint8_t v___x_1483_; 
v___x_1482_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1483_ = l_Lean_Expr_isConstOf(v___x_1475_, v___x_1482_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; uint8_t v___x_1485_; 
v___x_1484_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1485_ = l_Lean_Expr_isConstOf(v___x_1475_, v___x_1484_);
lean_dec_ref(v___x_1475_);
if (v___x_1485_ == 0)
{
lean_dec_ref(v_arg_1474_);
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_1474_, v___y_1447_);
if (lean_ptr_tag(v___x_1486_) == 0)
{
lean_object* v_a_1487_; uint8_t v___x_1488_; 
v_a_1487_ = lean_ctor_get(v___x_1486_, 0);
lean_inc(v_a_1487_);
lean_dec_ref_known(v___x_1486_, 1);
v___x_1488_ = lean_unbox(v_a_1487_);
lean_dec(v_a_1487_);
if (v___x_1488_ == 0)
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1489_; 
lean_dec_ref(v_e_1445_);
lean_inc_ref(v_arg_1473_);
v___x_1489_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1473_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1489_) == 0)
{
lean_object* v_a_1490_; lean_object* v_fst_1491_; lean_object* v_snd_1492_; lean_object* v___x_1493_; 
v_a_1490_ = lean_ctor_get(v___x_1489_, 0);
lean_inc(v_a_1490_);
lean_dec_ref_known(v___x_1489_, 1);
v_fst_1491_ = lean_ctor_get(v_a_1490_, 0);
lean_inc(v_fst_1491_);
v_snd_1492_ = lean_ctor_get(v_a_1490_, 1);
lean_inc(v_snd_1492_);
lean_dec(v_a_1490_);
lean_inc_ref(v_arg_1472_);
v___x_1493_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1472_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1493_) == 0)
{
lean_object* v_a_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1513_; 
v_a_1494_ = lean_ctor_get(v___x_1493_, 0);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1493_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1496_ = v___x_1493_;
v_isShared_1497_ = v_isSharedCheck_1513_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_a_1494_);
lean_dec(v___x_1493_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1513_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v_fst_1498_; lean_object* v_snd_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1512_; 
v_fst_1498_ = lean_ctor_get(v_a_1494_, 0);
v_snd_1499_ = lean_ctor_get(v_a_1494_, 1);
v_isSharedCheck_1512_ = !lean_is_exclusive(v_a_1494_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1501_ = v_a_1494_;
v_isShared_1502_ = v_isSharedCheck_1512_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_snd_1499_);
lean_inc(v_fst_1498_);
lean_dec(v_a_1494_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1512_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1503_; lean_object* v_h_1504_; lean_object* v___x_1505_; lean_object* v___x_1507_; 
v___x_1503_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2);
lean_inc(v_fst_1498_);
lean_inc(v_fst_1491_);
v_h_1504_ = l_Lean_mkApp6(v___x_1503_, v_arg_1473_, v_arg_1472_, v_fst_1491_, v_fst_1498_, v_snd_1492_, v_snd_1499_);
v___x_1505_ = l_Lean_mkIntAdd(v_fst_1491_, v_fst_1498_);
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 1, v_h_1504_);
lean_ctor_set(v___x_1501_, 0, v___x_1505_);
v___x_1507_ = v___x_1501_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1505_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_h_1504_);
v___x_1507_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
lean_object* v___x_1509_; 
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 0, v___x_1507_);
v___x_1509_ = v___x_1496_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1507_);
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
else
{
lean_dec(v_snd_1492_);
lean_dec(v_fst_1491_);
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1493_;
}
}
else
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1489_;
}
}
}
else
{
lean_object* v_a_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1521_; 
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
lean_dec_ref(v_e_1445_);
v_a_1514_ = lean_ctor_get(v___x_1486_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1516_ = v___x_1486_;
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_a_1514_);
lean_dec(v___x_1486_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1519_; 
if (v_isShared_1517_ == 0)
{
v___x_1519_ = v___x_1516_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v_a_1514_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
}
}
else
{
lean_object* v___x_1522_; 
lean_dec_ref(v___x_1475_);
v___x_1522_ = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_arg_1474_, v___y_1447_);
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; uint8_t v___x_1524_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1523_);
lean_dec_ref_known(v___x_1522_, 1);
v___x_1524_ = lean_unbox(v_a_1523_);
lean_dec(v_a_1523_);
if (v___x_1524_ == 0)
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1525_; 
lean_dec_ref(v_e_1445_);
lean_inc_ref(v_arg_1473_);
v___x_1525_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1473_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1525_) == 0)
{
lean_object* v_a_1526_; lean_object* v_fst_1527_; lean_object* v_snd_1528_; lean_object* v___x_1529_; 
v_a_1526_ = lean_ctor_get(v___x_1525_, 0);
lean_inc(v_a_1526_);
lean_dec_ref_known(v___x_1525_, 1);
v_fst_1527_ = lean_ctor_get(v_a_1526_, 0);
lean_inc(v_fst_1527_);
v_snd_1528_ = lean_ctor_get(v_a_1526_, 1);
lean_inc(v_snd_1528_);
lean_dec(v_a_1526_);
lean_inc_ref(v_arg_1472_);
v___x_1529_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1472_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1529_) == 0)
{
lean_object* v_a_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1549_; 
v_a_1530_ = lean_ctor_get(v___x_1529_, 0);
v_isSharedCheck_1549_ = !lean_is_exclusive(v___x_1529_);
if (v_isSharedCheck_1549_ == 0)
{
v___x_1532_ = v___x_1529_;
v_isShared_1533_ = v_isSharedCheck_1549_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_a_1530_);
lean_dec(v___x_1529_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1549_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v_fst_1534_; lean_object* v_snd_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1548_; 
v_fst_1534_ = lean_ctor_get(v_a_1530_, 0);
v_snd_1535_ = lean_ctor_get(v_a_1530_, 1);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_a_1530_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1537_ = v_a_1530_;
v_isShared_1538_ = v_isSharedCheck_1548_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_snd_1535_);
lean_inc(v_fst_1534_);
lean_dec(v_a_1530_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1548_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v___x_1539_; lean_object* v_h_1540_; lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1539_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2);
lean_inc(v_fst_1534_);
lean_inc(v_fst_1527_);
v_h_1540_ = l_Lean_mkApp6(v___x_1539_, v_arg_1473_, v_arg_1472_, v_fst_1527_, v_fst_1534_, v_snd_1528_, v_snd_1535_);
v___x_1541_ = l_Lean_mkIntMul(v_fst_1527_, v_fst_1534_);
if (v_isShared_1538_ == 0)
{
lean_ctor_set(v___x_1537_, 1, v_h_1540_);
lean_ctor_set(v___x_1537_, 0, v___x_1541_);
v___x_1543_ = v___x_1537_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_h_1540_);
v___x_1543_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1545_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 0, v___x_1543_);
v___x_1545_ = v___x_1532_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v___x_1543_);
v___x_1545_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
return v___x_1545_;
}
}
}
}
}
else
{
lean_dec(v_snd_1528_);
lean_dec(v_fst_1527_);
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1529_;
}
}
else
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1525_;
}
}
}
else
{
lean_object* v_a_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1557_; 
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
lean_dec_ref(v_e_1445_);
v_a_1550_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1557_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1552_ = v___x_1522_;
v_isShared_1553_ = v_isSharedCheck_1557_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_a_1550_);
lean_dec(v___x_1522_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1557_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___x_1555_; 
if (v_isShared_1553_ == 0)
{
v___x_1555_ = v___x_1552_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_a_1550_);
v___x_1555_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
return v___x_1555_;
}
}
}
}
}
else
{
lean_object* v___x_1558_; 
lean_dec_ref(v___x_1475_);
v___x_1558_ = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_arg_1474_, v___y_1447_);
if (lean_ptr_tag(v___x_1558_) == 0)
{
lean_object* v_a_1559_; uint8_t v___x_1560_; 
v_a_1559_ = lean_ctor_get(v___x_1558_, 0);
lean_inc(v_a_1559_);
lean_dec_ref_known(v___x_1558_, 1);
v___x_1560_ = lean_unbox(v_a_1559_);
lean_dec(v_a_1559_);
if (v___x_1560_ == 0)
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1561_; 
lean_dec_ref(v_e_1445_);
lean_inc_ref(v_arg_1473_);
v___x_1561_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1473_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1561_) == 0)
{
lean_object* v_a_1562_; lean_object* v_fst_1563_; lean_object* v_snd_1564_; lean_object* v___x_1565_; 
v_a_1562_ = lean_ctor_get(v___x_1561_, 0);
lean_inc(v_a_1562_);
lean_dec_ref_known(v___x_1561_, 1);
v_fst_1563_ = lean_ctor_get(v_a_1562_, 0);
lean_inc(v_fst_1563_);
v_snd_1564_ = lean_ctor_get(v_a_1562_, 1);
lean_inc(v_snd_1564_);
lean_dec(v_a_1562_);
lean_inc_ref(v_arg_1472_);
v___x_1565_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1472_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1585_; 
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1565_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1568_ = v___x_1565_;
v_isShared_1569_ = v_isSharedCheck_1585_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_a_1566_);
lean_dec(v___x_1565_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1585_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v_fst_1570_; lean_object* v_snd_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1584_; 
v_fst_1570_ = lean_ctor_get(v_a_1566_, 0);
v_snd_1571_ = lean_ctor_get(v_a_1566_, 1);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_a_1566_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1573_ = v_a_1566_;
v_isShared_1574_ = v_isSharedCheck_1584_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_snd_1571_);
lean_inc(v_fst_1570_);
lean_dec(v_a_1566_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1584_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v___x_1575_; lean_object* v_h_1576_; lean_object* v___x_1577_; lean_object* v___x_1579_; 
v___x_1575_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2);
lean_inc(v_fst_1570_);
lean_inc(v_fst_1563_);
v_h_1576_ = l_Lean_mkApp6(v___x_1575_, v_arg_1473_, v_arg_1472_, v_fst_1563_, v_fst_1570_, v_snd_1564_, v_snd_1571_);
v___x_1577_ = l_Lean_mkIntDiv(v_fst_1563_, v_fst_1570_);
if (v_isShared_1574_ == 0)
{
lean_ctor_set(v___x_1573_, 1, v_h_1576_);
lean_ctor_set(v___x_1573_, 0, v___x_1577_);
v___x_1579_ = v___x_1573_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1577_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_h_1576_);
v___x_1579_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1581_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 0, v___x_1579_);
v___x_1581_ = v___x_1568_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1579_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
}
}
else
{
lean_dec(v_snd_1564_);
lean_dec(v_fst_1563_);
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1565_;
}
}
else
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1561_;
}
}
}
else
{
lean_object* v_a_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1593_; 
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
lean_dec_ref(v_e_1445_);
v_a_1586_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1588_ = v___x_1558_;
v_isShared_1589_ = v_isSharedCheck_1593_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_a_1586_);
lean_dec(v___x_1558_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1593_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1591_; 
if (v_isShared_1589_ == 0)
{
v___x_1591_ = v___x_1588_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_a_1586_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
}
}
else
{
lean_object* v___x_1594_; 
lean_dec_ref(v___x_1475_);
v___x_1594_ = l_Lean_Meta_Structural_isInstHModNat___redArg(v_arg_1474_, v___y_1447_);
if (lean_ptr_tag(v___x_1594_) == 0)
{
lean_object* v_a_1595_; uint8_t v___x_1596_; 
v_a_1595_ = lean_ctor_get(v___x_1594_, 0);
lean_inc(v_a_1595_);
lean_dec_ref_known(v___x_1594_, 1);
v___x_1596_ = lean_unbox(v_a_1595_);
lean_dec(v_a_1595_);
if (v___x_1596_ == 0)
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1597_; 
lean_dec_ref(v_e_1445_);
lean_inc_ref(v_arg_1473_);
v___x_1597_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1473_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1597_) == 0)
{
lean_object* v_a_1598_; lean_object* v_fst_1599_; lean_object* v_snd_1600_; lean_object* v___x_1601_; 
v_a_1598_ = lean_ctor_get(v___x_1597_, 0);
lean_inc(v_a_1598_);
lean_dec_ref_known(v___x_1597_, 1);
v_fst_1599_ = lean_ctor_get(v_a_1598_, 0);
lean_inc(v_fst_1599_);
v_snd_1600_ = lean_ctor_get(v_a_1598_, 1);
lean_inc(v_snd_1600_);
lean_dec(v_a_1598_);
lean_inc_ref(v_arg_1472_);
v___x_1601_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1472_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1601_) == 0)
{
lean_object* v_a_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1621_; 
v_a_1602_ = lean_ctor_get(v___x_1601_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___x_1601_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1604_ = v___x_1601_;
v_isShared_1605_ = v_isSharedCheck_1621_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_a_1602_);
lean_dec(v___x_1601_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1621_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v_fst_1606_; lean_object* v_snd_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1620_; 
v_fst_1606_ = lean_ctor_get(v_a_1602_, 0);
v_snd_1607_ = lean_ctor_get(v_a_1602_, 1);
v_isSharedCheck_1620_ = !lean_is_exclusive(v_a_1602_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1609_ = v_a_1602_;
v_isShared_1610_ = v_isSharedCheck_1620_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_snd_1607_);
lean_inc(v_fst_1606_);
lean_dec(v_a_1602_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1620_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1611_; lean_object* v_h_1612_; lean_object* v___x_1613_; lean_object* v___x_1615_; 
v___x_1611_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2);
lean_inc(v_fst_1606_);
lean_inc(v_fst_1599_);
v_h_1612_ = l_Lean_mkApp6(v___x_1611_, v_arg_1473_, v_arg_1472_, v_fst_1599_, v_fst_1606_, v_snd_1600_, v_snd_1607_);
v___x_1613_ = l_Lean_mkIntMod(v_fst_1599_, v_fst_1606_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 1, v_h_1612_);
lean_ctor_set(v___x_1609_, 0, v___x_1613_);
v___x_1615_ = v___x_1609_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v_h_1612_);
v___x_1615_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1617_; 
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 0, v___x_1615_);
v___x_1617_ = v___x_1604_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1615_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
}
}
}
else
{
lean_dec(v_snd_1600_);
lean_dec(v_fst_1599_);
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1601_;
}
}
else
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1597_;
}
}
}
else
{
lean_object* v_a_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1629_; 
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
lean_dec_ref(v_e_1445_);
v_a_1622_ = lean_ctor_get(v___x_1594_, 0);
v_isSharedCheck_1629_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1624_ = v___x_1594_;
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_a_1622_);
lean_dec(v___x_1594_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1627_; 
if (v_isShared_1625_ == 0)
{
v___x_1627_ = v___x_1624_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_a_1622_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
}
}
else
{
lean_object* v___x_1630_; 
lean_dec_ref(v___x_1475_);
v___x_1630_ = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_arg_1474_, v___y_1447_);
if (lean_ptr_tag(v___x_1630_) == 0)
{
lean_object* v_a_1631_; uint8_t v___x_1632_; 
v_a_1631_ = lean_ctor_get(v___x_1630_, 0);
lean_inc(v_a_1631_);
lean_dec_ref_known(v___x_1630_, 1);
v___x_1632_ = lean_unbox(v_a_1631_);
lean_dec(v_a_1631_);
if (v___x_1632_ == 0)
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
else
{
lean_object* v___x_1633_; 
lean_dec_ref(v_e_1445_);
lean_inc_ref(v_arg_1473_);
v___x_1633_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1473_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1633_) == 0)
{
lean_object* v_a_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1653_; 
v_a_1634_ = lean_ctor_get(v___x_1633_, 0);
v_isSharedCheck_1653_ = !lean_is_exclusive(v___x_1633_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1636_ = v___x_1633_;
v_isShared_1637_ = v_isSharedCheck_1653_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_a_1634_);
lean_dec(v___x_1633_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1653_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v_fst_1638_; lean_object* v_snd_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1652_; 
v_fst_1638_ = lean_ctor_get(v_a_1634_, 0);
v_snd_1639_ = lean_ctor_get(v_a_1634_, 1);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_a_1634_);
if (v_isSharedCheck_1652_ == 0)
{
v___x_1641_ = v_a_1634_;
v_isShared_1642_ = v_isSharedCheck_1652_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_snd_1639_);
lean_inc(v_fst_1638_);
lean_dec(v_a_1634_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1652_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1643_; lean_object* v_h_1644_; lean_object* v___x_1645_; lean_object* v___x_1647_; 
v___x_1643_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2);
lean_inc(v_fst_1638_);
lean_inc_ref(v_arg_1472_);
v_h_1644_ = l_Lean_mkApp4(v___x_1643_, v_arg_1473_, v_arg_1472_, v_fst_1638_, v_snd_1639_);
v___x_1645_ = l_Lean_mkIntPowNat(v_fst_1638_, v_arg_1472_);
if (v_isShared_1642_ == 0)
{
lean_ctor_set(v___x_1641_, 1, v_h_1644_);
lean_ctor_set(v___x_1641_, 0, v___x_1645_);
v___x_1647_ = v___x_1641_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1645_);
lean_ctor_set(v_reuseFailAlloc_1651_, 1, v_h_1644_);
v___x_1647_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
lean_object* v___x_1649_; 
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 0, v___x_1647_);
v___x_1649_ = v___x_1636_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
return v___x_1649_;
}
}
}
}
}
else
{
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
return v___x_1633_;
}
}
}
else
{
lean_object* v_a_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1661_; 
lean_dec_ref(v_arg_1473_);
lean_dec_ref(v_arg_1472_);
lean_dec_ref(v_e_1445_);
v_a_1654_ = lean_ctor_get(v___x_1630_, 0);
v_isSharedCheck_1661_ = !lean_is_exclusive(v___x_1630_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1656_ = v___x_1630_;
v_isShared_1657_ = v_isSharedCheck_1661_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_a_1654_);
lean_dec(v___x_1630_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1661_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v___x_1659_; 
if (v_isShared_1657_ == 0)
{
v___x_1659_ = v___x_1656_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_a_1654_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
return v___x_1659_;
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
lean_object* v___x_1662_; 
lean_dec_ref(v___x_1464_);
lean_dec_ref(v___x_1462_);
lean_dec_ref(v___x_1460_);
lean_dec_ref(v___x_1458_);
v___x_1662_ = l_Lean_Meta_getNatValue_x3f(v_e_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
if (lean_ptr_tag(v___x_1662_) == 0)
{
lean_object* v_a_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1676_; 
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1665_ = v___x_1662_;
v_isShared_1666_ = v_isSharedCheck_1676_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_a_1663_);
lean_dec(v___x_1662_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1676_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
if (lean_obj_tag(v_a_1663_) == 1)
{
lean_object* v_val_1667_; lean_object* v___x_1668_; lean_object* v_h_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1674_; 
v_val_1667_ = lean_ctor_get(v_a_1663_, 0);
lean_inc(v_val_1667_);
lean_dec_ref_known(v_a_1663_, 1);
v___x_1668_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4);
v_h_1669_ = l_Lean_Expr_app___override(v___x_1668_, v_e_1445_);
v___x_1670_ = lean_nat_to_int(v_val_1667_);
v___x_1671_ = l_Lean_mkIntLit(v___x_1670_);
lean_dec(v___x_1670_);
v___x_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1671_);
lean_ctor_set(v___x_1672_, 1, v_h_1669_);
if (v_isShared_1666_ == 0)
{
lean_ctor_set(v___x_1665_, 0, v___x_1672_);
v___x_1674_ = v___x_1665_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1672_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
else
{
lean_del_object(v___x_1665_);
lean_dec(v_a_1663_);
v_e_1452_ = v_e_1445_;
goto v___jp_1451_;
}
}
}
else
{
lean_object* v_a_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1684_; 
lean_dec_ref(v_e_1445_);
v_a_1677_ = lean_ctor_get(v___x_1662_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1679_ = v___x_1662_;
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_a_1677_);
lean_dec(v___x_1662_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1682_; 
if (v_isShared_1680_ == 0)
{
v___x_1682_ = v___x_1679_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_a_1677_);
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
}
}
}
}
else
{
lean_object* v_a_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1692_; 
lean_dec_ref(v_e_1445_);
v_a_1685_ = lean_ctor_get(v___x_1456_, 0);
v_isSharedCheck_1692_ = !lean_is_exclusive(v___x_1456_);
if (v_isSharedCheck_1692_ == 0)
{
v___x_1687_ = v___x_1456_;
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_a_1685_);
lean_dec(v___x_1456_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1692_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1690_; 
if (v_isShared_1688_ == 0)
{
v___x_1690_ = v___x_1687_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_a_1685_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
v___jp_1451_:
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1453_ = l_Lean_mkIntNatCast(v_e_1452_);
v___x_1454_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl(v___x_1453_);
v___x_1455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1454_);
return v___x_1455_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0___boxed(lean_object* v_e_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_e_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_);
lean_dec(v___y_1697_);
lean_dec_ref(v___y_1696_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(lean_object* v_e_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_){
_start:
{
lean_object* v___x_1706_; 
v___x_1706_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_e_1700_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_);
if (lean_ptr_tag(v___x_1706_) == 0)
{
lean_object* v_a_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1715_; 
v_a_1707_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1709_ = v___x_1706_;
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_a_1707_);
lean_dec(v___x_1706_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v_fst_1711_; lean_object* v___x_1713_; 
v_fst_1711_ = lean_ctor_get(v_a_1707_, 0);
lean_inc(v_fst_1711_);
lean_dec(v_a_1707_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 0, v_fst_1711_);
v___x_1713_ = v___x_1709_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_fst_1711_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
else
{
lean_object* v_a_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1723_; 
v_a_1716_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1723_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1723_ == 0)
{
v___x_1718_ = v___x_1706_;
v_isShared_1719_ = v_isSharedCheck_1723_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_a_1716_);
lean_dec(v___x_1706_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1723_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1721_; 
if (v_isShared_1719_ == 0)
{
v___x_1721_ = v___x_1718_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_a_1716_);
v___x_1721_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
return v___x_1721_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr___boxed(lean_object* v_e_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_e_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_);
lean_dec(v_a_1728_);
lean_dec_ref(v_a_1727_);
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
return v_res_1730_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5(void){
_start:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1739_ = lean_unsigned_to_nat(1u);
v___x_1740_ = lean_nat_to_int(v___x_1739_);
return v___x_1740_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6(void){
_start:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1741_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5);
v___x_1742_ = lean_int_neg(v___x_1741_);
return v___x_1742_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7(void){
_start:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1743_ = lean_unsigned_to_nat(0u);
v___x_1744_ = lean_nat_to_int(v___x_1743_);
return v___x_1744_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8(void){
_start:
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1745_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7);
v___x_1746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(lean_object* v_e_1747_, lean_object* v_x_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = l_Lean_Expr_cleanupAnnotations(v_e_1747_);
v___x_1764_ = l_Lean_Expr_isApp(v___x_1763_);
if (v___x_1764_ == 0)
{
lean_dec_ref(v___x_1763_);
lean_dec(v_x_1748_);
goto v___jp_1760_;
}
else
{
lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1763_);
v___x_1766_ = l_Lean_Expr_isApp(v___x_1765_);
if (v___x_1766_ == 0)
{
lean_dec_ref(v___x_1765_);
lean_dec_ref(v___x_1763_);
lean_dec(v_x_1748_);
goto v___jp_1760_;
}
else
{
lean_object* v___x_1767_; uint8_t v___x_1768_; 
v___x_1767_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1765_);
v___x_1768_ = l_Lean_Expr_isApp(v___x_1767_);
if (v___x_1768_ == 0)
{
lean_dec_ref(v___x_1767_);
lean_dec_ref(v___x_1765_);
lean_dec_ref(v___x_1763_);
lean_dec(v_x_1748_);
goto v___jp_1760_;
}
else
{
lean_object* v___x_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v___x_1769_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1767_);
lean_dec_ref(v___x_1767_);
v___x_1770_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_1771_ = l_Lean_Expr_isConstOf(v___x_1769_, v___x_1770_);
lean_dec_ref(v___x_1769_);
if (v___x_1771_ == 0)
{
lean_dec_ref(v___x_1765_);
lean_dec_ref(v___x_1763_);
lean_dec(v_x_1748_);
goto v___jp_1760_;
}
else
{
lean_object* v_arg_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; uint8_t v___x_1775_; 
v_arg_1772_ = lean_ctor_get(v___x_1765_, 1);
lean_inc_ref(v_arg_1772_);
lean_dec_ref(v___x_1765_);
v___x_1773_ = l_Lean_Expr_cleanupAnnotations(v_arg_1772_);
lean_dec_ref(v_arg_1772_);
v___x_1774_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4));
v___x_1775_ = l_Lean_Expr_isConstOf(v___x_1773_, v___x_1774_);
lean_dec_ref(v___x_1773_);
if (v___x_1775_ == 0)
{
lean_object* v___x_1776_; lean_object* v___x_1777_; 
lean_dec_ref(v___x_1763_);
lean_dec(v_x_1748_);
v___x_1776_ = lean_box(0);
v___x_1777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
return v___x_1777_;
}
else
{
lean_object* v_arg_1778_; lean_object* v___x_1779_; uint8_t v___x_1780_; 
v_arg_1778_ = lean_ctor_get(v___x_1763_, 1);
lean_inc_ref(v_arg_1778_);
lean_dec_ref(v___x_1763_);
v___x_1779_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1780_ = l_Lean_Expr_isAppOf(v_arg_1778_, v___x_1779_);
if (v___x_1780_ == 0)
{
lean_object* v___x_1781_; 
v___x_1781_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1749_, v_a_1757_);
if (lean_ptr_tag(v___x_1781_) == 0)
{
lean_object* v_a_1782_; lean_object* v___x_1784_; uint8_t v_isShared_1785_; uint8_t v_isSharedCheck_1808_; 
v_a_1782_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1808_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1784_ = v___x_1781_;
v_isShared_1785_ = v_isSharedCheck_1808_;
goto v_resetjp_1783_;
}
else
{
lean_inc(v_a_1782_);
lean_dec(v___x_1781_);
v___x_1784_ = lean_box(0);
v_isShared_1785_ = v_isSharedCheck_1808_;
goto v_resetjp_1783_;
}
v_resetjp_1783_:
{
lean_object* v_natDef_1786_; uint8_t v___x_1787_; 
v_natDef_1786_ = lean_ctor_get(v_a_1782_, 4);
lean_inc_ref(v_natDef_1786_);
lean_dec(v_a_1782_);
v___x_1787_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_natDef_1786_, v_arg_1778_);
lean_dec_ref(v_natDef_1786_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; 
lean_del_object(v___x_1784_);
lean_inc_ref(v_arg_1778_);
v___x_1788_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v_arg_1778_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_);
if (lean_ptr_tag(v___x_1788_) == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
lean_dec_ref_known(v___x_1788_, 1);
v___x_1789_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6);
v___x_1790_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8);
v___x_1791_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1789_);
lean_ctor_set(v___x_1791_, 1, v_x_1748_);
lean_ctor_set(v___x_1791_, 2, v___x_1790_);
v___x_1792_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1792_, 0, v_arg_1778_);
v___x_1793_ = lean_box(0);
v___x_1794_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1791_);
lean_ctor_set(v___x_1794_, 1, v___x_1792_);
lean_ctor_set(v___x_1794_, 2, v___x_1793_);
v___x_1795_ = lean_grind_cutsat_assert_le(v___x_1794_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_);
return v___x_1795_;
}
else
{
lean_object* v_a_1796_; lean_object* v___x_1798_; uint8_t v_isShared_1799_; uint8_t v_isSharedCheck_1803_; 
lean_dec_ref(v_arg_1778_);
lean_dec(v_x_1748_);
v_a_1796_ = lean_ctor_get(v___x_1788_, 0);
v_isSharedCheck_1803_ = !lean_is_exclusive(v___x_1788_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1798_ = v___x_1788_;
v_isShared_1799_ = v_isSharedCheck_1803_;
goto v_resetjp_1797_;
}
else
{
lean_inc(v_a_1796_);
lean_dec(v___x_1788_);
v___x_1798_ = lean_box(0);
v_isShared_1799_ = v_isSharedCheck_1803_;
goto v_resetjp_1797_;
}
v_resetjp_1797_:
{
lean_object* v___x_1801_; 
if (v_isShared_1799_ == 0)
{
v___x_1801_ = v___x_1798_;
goto v_reusejp_1800_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v_a_1796_);
v___x_1801_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1800_;
}
v_reusejp_1800_:
{
return v___x_1801_;
}
}
}
}
else
{
lean_object* v___x_1804_; lean_object* v___x_1806_; 
lean_dec_ref(v_arg_1778_);
lean_dec(v_x_1748_);
v___x_1804_ = lean_box(0);
if (v_isShared_1785_ == 0)
{
lean_ctor_set(v___x_1784_, 0, v___x_1804_);
v___x_1806_ = v___x_1784_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v___x_1804_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
}
else
{
lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1816_; 
lean_dec_ref(v_arg_1778_);
lean_dec(v_x_1748_);
v_a_1809_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1816_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1811_ = v___x_1781_;
v_isShared_1812_ = v_isSharedCheck_1816_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1781_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1816_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1814_; 
if (v_isShared_1812_ == 0)
{
v___x_1814_ = v___x_1811_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v_a_1809_);
v___x_1814_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
return v___x_1814_;
}
}
}
}
else
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
lean_dec_ref(v_arg_1778_);
lean_dec(v_x_1748_);
v___x_1817_ = lean_box(0);
v___x_1818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1817_);
return v___x_1818_;
}
}
}
}
}
}
v___jp_1760_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1761_ = lean_box(0);
v___x_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1761_);
return v___x_1762_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___boxed(lean_object* v_e_1819_, lean_object* v_x_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(v_e_1819_, v_x_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_, v_a_1830_);
lean_dec(v_a_1830_);
lean_dec_ref(v_a_1829_);
lean_dec(v_a_1828_);
lean_dec_ref(v_a_1827_);
lean_dec(v_a_1826_);
lean_dec_ref(v_a_1825_);
lean_dec(v_a_1824_);
lean_dec_ref(v_a_1823_);
lean_dec(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_e_1819_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(lean_object* v_e_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1834_, v_a_1835_);
if (lean_ptr_tag(v___x_1837_) == 0)
{
lean_object* v_a_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1848_; 
v_a_1838_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1848_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1840_ = v___x_1837_;
v_isShared_1841_ = v_isSharedCheck_1848_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_a_1838_);
lean_dec(v___x_1837_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1848_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v_natToIntMap_1842_; uint8_t v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1846_; 
v_natToIntMap_1842_ = lean_ctor_get(v_a_1838_, 3);
lean_inc_ref(v_natToIntMap_1842_);
lean_dec(v_a_1838_);
v___x_1843_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_natToIntMap_1842_, v_e_1833_);
lean_dec_ref(v_natToIntMap_1842_);
v___x_1844_ = lean_box(v___x_1843_);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 0, v___x_1844_);
v___x_1846_ = v___x_1840_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v___x_1844_);
v___x_1846_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
return v___x_1846_;
}
}
}
else
{
lean_object* v_a_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1856_; 
v_a_1849_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1856_ == 0)
{
v___x_1851_ = v___x_1837_;
v_isShared_1852_ = v_isSharedCheck_1856_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_a_1849_);
lean_dec(v___x_1837_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1856_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1854_; 
if (v_isShared_1852_ == 0)
{
v___x_1854_ = v___x_1851_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_a_1849_);
v___x_1854_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
return v___x_1854_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg___boxed(lean_object* v_e_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(v_e_1857_, v_a_1858_, v_a_1859_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_e_1857_);
return v_res_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm(lean_object* v_e_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_){
_start:
{
lean_object* v___x_1874_; 
v___x_1874_ = l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(v_e_1862_, v_a_1863_, v_a_1871_);
return v___x_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___boxed(lean_object* v_e_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm(v_e_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
lean_dec(v_a_1885_);
lean_dec_ref(v_a_1884_);
lean_dec(v_a_1883_);
lean_dec_ref(v_a_1882_);
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
lean_dec(v_a_1879_);
lean_dec_ref(v_a_1878_);
lean_dec(v_a_1877_);
lean_dec(v_a_1876_);
lean_dec_ref(v_e_1875_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(lean_object* v_e_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v___y_1899_; lean_object* v___x_1931_; 
lean_inc_ref(v_e_1888_);
v___x_1931_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1888_, v_a_1890_);
if (lean_ptr_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
lean_inc(v_a_1932_);
lean_dec_ref_known(v___x_1931_, 1);
v___x_1933_ = l_Lean_Expr_cleanupAnnotations(v_a_1932_);
lean_dec(v_a_1932_);
v___x_1934_ = l_Lean_Expr_isApp(v___x_1933_);
if (v___x_1934_ == 0)
{
lean_dec_ref(v___x_1933_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v___x_1935_; uint8_t v___x_1936_; 
v___x_1935_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1933_);
v___x_1936_ = l_Lean_Expr_isApp(v___x_1935_);
if (v___x_1936_ == 0)
{
lean_dec_ref(v___x_1935_);
lean_dec_ref(v___x_1933_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v___x_1937_; uint8_t v___x_1938_; 
v___x_1937_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1935_);
v___x_1938_ = l_Lean_Expr_isApp(v___x_1937_);
if (v___x_1938_ == 0)
{
lean_dec_ref(v___x_1937_);
lean_dec_ref(v___x_1935_);
lean_dec_ref(v___x_1933_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v___x_1939_; lean_object* v___x_1940_; uint8_t v___x_1941_; 
v___x_1939_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1937_);
v___x_1940_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1941_ = l_Lean_Expr_isConstOf(v___x_1939_, v___x_1940_);
if (v___x_1941_ == 0)
{
uint8_t v___x_1942_; 
v___x_1942_ = l_Lean_Expr_isApp(v___x_1939_);
if (v___x_1942_ == 0)
{
lean_dec_ref(v___x_1939_);
lean_dec_ref(v___x_1937_);
lean_dec_ref(v___x_1935_);
lean_dec_ref(v___x_1933_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v___x_1943_; uint8_t v___x_1944_; 
v___x_1943_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1939_);
lean_dec_ref(v___x_1939_);
v___x_1944_ = l_Lean_Expr_isApp(v___x_1943_);
if (v___x_1944_ == 0)
{
lean_dec_ref(v___x_1943_);
lean_dec_ref(v___x_1937_);
lean_dec_ref(v___x_1935_);
lean_dec_ref(v___x_1933_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v___x_1945_; uint8_t v___x_1946_; 
v___x_1945_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1943_);
lean_dec_ref(v___x_1943_);
v___x_1946_ = l_Lean_Expr_isApp(v___x_1945_);
if (v___x_1946_ == 0)
{
lean_dec_ref(v___x_1945_);
lean_dec_ref(v___x_1937_);
lean_dec_ref(v___x_1935_);
lean_dec_ref(v___x_1933_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v_arg_1947_; lean_object* v_arg_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; uint8_t v___x_1951_; 
v_arg_1947_ = lean_ctor_get(v___x_1935_, 1);
lean_inc_ref(v_arg_1947_);
lean_dec_ref(v___x_1935_);
v_arg_1948_ = lean_ctor_get(v___x_1937_, 1);
lean_inc_ref(v_arg_1948_);
lean_dec_ref(v___x_1937_);
v___x_1949_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1945_);
lean_dec_ref(v___x_1945_);
v___x_1950_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_1951_ = l_Lean_Expr_isConstOf(v___x_1949_, v___x_1950_);
if (v___x_1951_ == 0)
{
lean_object* v___x_1952_; uint8_t v___x_1953_; 
v___x_1952_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_1953_ = l_Lean_Expr_isConstOf(v___x_1949_, v___x_1952_);
if (v___x_1953_ == 0)
{
lean_object* v_arg_1954_; lean_object* v___x_1955_; uint8_t v___x_1956_; 
v_arg_1954_ = lean_ctor_get(v___x_1933_, 1);
lean_inc_ref(v_arg_1954_);
lean_dec_ref(v___x_1933_);
v___x_1955_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_1956_ = l_Lean_Expr_isConstOf(v___x_1949_, v___x_1955_);
if (v___x_1956_ == 0)
{
lean_object* v___x_1957_; uint8_t v___x_1958_; 
v___x_1957_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1958_ = l_Lean_Expr_isConstOf(v___x_1949_, v___x_1957_);
if (v___x_1958_ == 0)
{
lean_object* v___x_1959_; uint8_t v___x_1960_; 
v___x_1959_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1960_ = l_Lean_Expr_isConstOf(v___x_1949_, v___x_1959_);
lean_dec_ref(v___x_1949_);
if (v___x_1960_ == 0)
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1948_);
lean_dec_ref(v_arg_1947_);
v___y_1899_ = v_a_1890_;
goto v___jp_1898_;
}
else
{
lean_object* v___x_1961_; 
lean_dec_ref(v_e_1888_);
v___x_1961_ = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_1948_, v_a_1890_);
if (lean_ptr_tag(v___x_1961_) == 0)
{
lean_object* v_a_1962_; uint8_t v___x_1963_; 
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
v___x_1963_ = lean_unbox(v_a_1962_);
if (v___x_1963_ == 0)
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1947_);
return v___x_1961_;
}
else
{
lean_object* v___x_1964_; 
lean_dec_ref_known(v___x_1961_, 1);
v___x_1964_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_arg_1947_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
if (lean_ptr_tag(v___x_1964_) == 0)
{
lean_object* v_a_1965_; uint8_t v___x_1966_; 
v_a_1965_ = lean_ctor_get(v___x_1964_, 0);
v___x_1966_ = lean_unbox(v_a_1965_);
if (v___x_1966_ == 0)
{
lean_dec_ref(v_arg_1954_);
return v___x_1964_;
}
else
{
lean_dec_ref_known(v___x_1964_, 1);
v_e_1888_ = v_arg_1954_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1954_);
return v___x_1964_;
}
}
}
else
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1947_);
return v___x_1961_;
}
}
}
else
{
lean_object* v___x_1968_; 
lean_dec_ref(v___x_1949_);
lean_dec_ref(v_e_1888_);
v___x_1968_ = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_1948_, v_a_1890_);
if (lean_ptr_tag(v___x_1968_) == 0)
{
lean_object* v_a_1969_; uint8_t v___x_1970_; 
v_a_1969_ = lean_ctor_get(v___x_1968_, 0);
v___x_1970_ = lean_unbox(v_a_1969_);
if (v___x_1970_ == 0)
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1947_);
return v___x_1968_;
}
else
{
lean_object* v___x_1971_; 
lean_dec_ref_known(v___x_1968_, 1);
v___x_1971_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_arg_1947_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
if (lean_ptr_tag(v___x_1971_) == 0)
{
lean_object* v_a_1972_; uint8_t v___x_1973_; 
v_a_1972_ = lean_ctor_get(v___x_1971_, 0);
v___x_1973_ = lean_unbox(v_a_1972_);
if (v___x_1973_ == 0)
{
lean_dec_ref(v_arg_1954_);
return v___x_1971_;
}
else
{
lean_dec_ref_known(v___x_1971_, 1);
v_e_1888_ = v_arg_1954_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1954_);
return v___x_1971_;
}
}
}
else
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1947_);
return v___x_1968_;
}
}
}
else
{
lean_object* v___x_1975_; 
lean_dec_ref(v___x_1949_);
lean_dec_ref(v_e_1888_);
v___x_1975_ = l_Lean_Meta_Structural_isInstHDivInt___redArg(v_arg_1948_, v_a_1890_);
if (lean_ptr_tag(v___x_1975_) == 0)
{
lean_object* v_a_1976_; uint8_t v___x_1977_; 
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
v___x_1977_ = lean_unbox(v_a_1976_);
if (v___x_1977_ == 0)
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1947_);
return v___x_1975_;
}
else
{
lean_object* v___x_1978_; 
lean_dec_ref_known(v___x_1975_, 1);
v___x_1978_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_arg_1947_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
if (lean_ptr_tag(v___x_1978_) == 0)
{
lean_object* v_a_1979_; uint8_t v___x_1980_; 
v_a_1979_ = lean_ctor_get(v___x_1978_, 0);
v___x_1980_ = lean_unbox(v_a_1979_);
if (v___x_1980_ == 0)
{
lean_dec_ref(v_arg_1954_);
return v___x_1978_;
}
else
{
lean_dec_ref_known(v___x_1978_, 1);
v_e_1888_ = v_arg_1954_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1954_);
return v___x_1978_;
}
}
}
else
{
lean_dec_ref(v_arg_1954_);
lean_dec_ref(v_arg_1947_);
return v___x_1975_;
}
}
}
else
{
lean_object* v___x_1982_; 
lean_dec_ref(v___x_1949_);
lean_dec_ref(v___x_1933_);
lean_dec_ref(v_e_1888_);
v___x_1982_ = l_Lean_Meta_Structural_isInstHModInt___redArg(v_arg_1948_, v_a_1890_);
if (lean_ptr_tag(v___x_1982_) == 0)
{
lean_object* v_a_1983_; uint8_t v___x_1984_; 
v_a_1983_ = lean_ctor_get(v___x_1982_, 0);
v___x_1984_ = lean_unbox(v_a_1983_);
if (v___x_1984_ == 0)
{
lean_dec_ref(v_arg_1947_);
return v___x_1982_;
}
else
{
lean_dec_ref_known(v___x_1982_, 1);
v_e_1888_ = v_arg_1947_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1947_);
return v___x_1982_;
}
}
}
else
{
lean_object* v___x_1986_; 
lean_dec_ref(v___x_1949_);
lean_dec_ref(v___x_1933_);
lean_dec_ref(v_e_1888_);
v___x_1986_ = l_Lean_Meta_Structural_isInstHPowInt___redArg(v_arg_1948_, v_a_1890_);
if (lean_ptr_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; uint8_t v___x_1988_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
v___x_1988_ = lean_unbox(v_a_1987_);
if (v___x_1988_ == 0)
{
lean_dec_ref(v_arg_1947_);
return v___x_1986_;
}
else
{
lean_dec_ref_known(v___x_1986_, 1);
v_e_1888_ = v_arg_1947_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1947_);
return v___x_1986_;
}
}
}
}
}
}
else
{
lean_object* v___x_1990_; 
lean_dec_ref(v___x_1939_);
lean_dec_ref(v___x_1937_);
lean_dec_ref(v___x_1935_);
lean_dec_ref(v___x_1933_);
v___x_1990_ = l_Lean_Meta_getIntValue_x3f(v_e_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2007_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
v_isSharedCheck_2007_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2007_ == 0)
{
v___x_1993_ = v___x_1990_;
v_isShared_1994_ = v_isSharedCheck_2007_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_a_1991_);
lean_dec(v___x_1990_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2007_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
if (lean_obj_tag(v_a_1991_) == 1)
{
lean_object* v_val_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_2000_; 
v_val_1995_ = lean_ctor_get(v_a_1991_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v_a_1991_, 1);
v___x_1996_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7);
v___x_1997_ = lean_int_dec_le(v___x_1996_, v_val_1995_);
lean_dec(v_val_1995_);
v___x_1998_ = lean_box(v___x_1997_);
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v___x_1998_);
v___x_2000_ = v___x_1993_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1998_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
else
{
uint8_t v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2005_; 
lean_dec(v_a_1991_);
v___x_2002_ = 0;
v___x_2003_ = lean_box(v___x_2002_);
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 0, v___x_2003_);
v___x_2005_ = v___x_1993_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v___x_2003_);
v___x_2005_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
return v___x_2005_;
}
}
}
}
else
{
lean_object* v_a_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2015_; 
v_a_2008_ = lean_ctor_get(v___x_1990_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_2010_ = v___x_1990_;
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_a_2008_);
lean_dec(v___x_1990_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2015_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2013_; 
if (v_isShared_2011_ == 0)
{
v___x_2013_ = v___x_2010_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v_a_2008_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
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
lean_object* v_a_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2023_; 
lean_dec_ref(v_e_1888_);
v_a_2016_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2018_ = v___x_1931_;
v_isShared_2019_ = v_isSharedCheck_2023_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_a_2016_);
lean_dec(v___x_1931_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2023_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v___x_2021_; 
if (v_isShared_2019_ == 0)
{
v___x_2021_ = v___x_2018_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v_a_2016_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
return v___x_2021_;
}
}
}
v___jp_1894_:
{
uint8_t v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; 
v___x_1895_ = 0;
v___x_1896_ = lean_box(v___x_1895_);
v___x_1897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1897_, 0, v___x_1896_);
return v___x_1897_;
}
v___jp_1898_:
{
lean_object* v___x_1900_; 
v___x_1900_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1888_, v___y_1899_);
if (lean_ptr_tag(v___x_1900_) == 0)
{
lean_object* v_a_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1922_; 
v_a_1901_ = lean_ctor_get(v___x_1900_, 0);
v_isSharedCheck_1922_ = !lean_is_exclusive(v___x_1900_);
if (v_isSharedCheck_1922_ == 0)
{
v___x_1903_ = v___x_1900_;
v_isShared_1904_ = v_isSharedCheck_1922_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_a_1901_);
lean_dec(v___x_1900_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1922_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; uint8_t v___x_1906_; 
v___x_1905_ = l_Lean_Expr_cleanupAnnotations(v_a_1901_);
lean_dec(v_a_1901_);
v___x_1906_ = l_Lean_Expr_isApp(v___x_1905_);
if (v___x_1906_ == 0)
{
lean_dec_ref(v___x_1905_);
lean_del_object(v___x_1903_);
goto v___jp_1894_;
}
else
{
lean_object* v___x_1907_; uint8_t v___x_1908_; 
v___x_1907_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1905_);
lean_dec_ref(v___x_1905_);
v___x_1908_ = l_Lean_Expr_isApp(v___x_1907_);
if (v___x_1908_ == 0)
{
lean_dec_ref(v___x_1907_);
lean_del_object(v___x_1903_);
goto v___jp_1894_;
}
else
{
lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1909_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1907_);
v___x_1910_ = l_Lean_Expr_isApp(v___x_1909_);
if (v___x_1910_ == 0)
{
lean_dec_ref(v___x_1909_);
lean_dec_ref(v___x_1907_);
lean_del_object(v___x_1903_);
goto v___jp_1894_;
}
else
{
lean_object* v___x_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; 
v___x_1911_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1909_);
lean_dec_ref(v___x_1909_);
v___x_1912_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_1913_ = l_Lean_Expr_isConstOf(v___x_1911_, v___x_1912_);
lean_dec_ref(v___x_1911_);
if (v___x_1913_ == 0)
{
lean_dec_ref(v___x_1907_);
lean_del_object(v___x_1903_);
goto v___jp_1894_;
}
else
{
lean_object* v_arg_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1920_; 
v_arg_1914_ = lean_ctor_get(v___x_1907_, 1);
lean_inc_ref(v_arg_1914_);
lean_dec_ref(v___x_1907_);
v___x_1915_ = l_Lean_Expr_cleanupAnnotations(v_arg_1914_);
lean_dec_ref(v_arg_1914_);
v___x_1916_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4));
v___x_1917_ = l_Lean_Expr_isConstOf(v___x_1915_, v___x_1916_);
lean_dec_ref(v___x_1915_);
v___x_1918_ = lean_box(v___x_1917_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 0, v___x_1918_);
v___x_1920_ = v___x_1903_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v___x_1918_);
v___x_1920_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
return v___x_1920_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_1923_; lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1930_; 
v_a_1923_ = lean_ctor_get(v___x_1900_, 0);
v_isSharedCheck_1930_ = !lean_is_exclusive(v___x_1900_);
if (v_isSharedCheck_1930_ == 0)
{
v___x_1925_ = v___x_1900_;
v_isShared_1926_ = v_isSharedCheck_1930_;
goto v_resetjp_1924_;
}
else
{
lean_inc(v_a_1923_);
lean_dec(v___x_1900_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1930_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
lean_object* v___x_1928_; 
if (v_isShared_1926_ == 0)
{
v___x_1928_ = v___x_1925_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v_a_1923_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg___boxed(lean_object* v_e_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
lean_object* v_res_2030_; 
v_res_2030_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_e_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_);
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
lean_dec(v_a_2026_);
lean_dec_ref(v_a_2025_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(lean_object* v_msg_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
lean_object* v___f_2038_; lean_object* v___x_1711__overap_2039_; lean_object* v___x_2040_; 
v___f_2038_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0));
v___x_1711__overap_2039_ = lean_panic_fn_borrowed(v___f_2038_, v_msg_2032_);
lean_inc(v___y_2036_);
lean_inc_ref(v___y_2035_);
lean_inc(v___y_2034_);
lean_inc_ref(v___y_2033_);
v___x_2040_ = lean_apply_5(v___x_1711__overap_2039_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, lean_box(0));
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___boxed(lean_object* v_msg_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(v_msg_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_);
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
return v_res_2047_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2051_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__2));
v___x_2052_ = lean_unsigned_to_nat(43u);
v___x_2053_ = lean_unsigned_to_nat(169u);
v___x_2054_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__1));
v___x_2055_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__0));
v___x_2056_ = l_mkPanicMessageWithDecl(v___x_2055_, v___x_2054_, v___x_2053_, v___x_2052_, v___x_2051_);
return v___x_2056_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7(void){
_start:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2063_ = lean_box(0);
v___x_2064_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6));
v___x_2065_ = l_Lean_mkConst(v___x_2064_, v___x_2063_);
return v___x_2065_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10(void){
_start:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2071_ = lean_box(0);
v___x_2072_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9));
v___x_2073_ = l_Lean_mkConst(v___x_2072_, v___x_2071_);
return v___x_2073_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13(void){
_start:
{
lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2079_ = lean_box(0);
v___x_2080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12));
v___x_2081_ = l_Lean_mkConst(v___x_2080_, v___x_2079_);
return v___x_2081_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16(void){
_start:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; 
v___x_2087_ = lean_box(0);
v___x_2088_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15));
v___x_2089_ = l_Lean_mkConst(v___x_2088_, v___x_2087_);
return v___x_2089_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19(void){
_start:
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v___x_2095_ = lean_box(0);
v___x_2096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18));
v___x_2097_ = l_Lean_mkConst(v___x_2096_, v___x_2095_);
return v___x_2097_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22(void){
_start:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; 
v___x_2103_ = lean_box(0);
v___x_2104_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21));
v___x_2105_ = l_Lean_mkConst(v___x_2104_, v___x_2103_);
return v___x_2105_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25(void){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2111_ = lean_box(0);
v___x_2112_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24));
v___x_2113_ = l_Lean_mkConst(v___x_2112_, v___x_2111_);
return v___x_2113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(lean_object* v_e_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_){
_start:
{
lean_object* v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2123_; lean_object* v___y_2124_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; lean_object* v___y_2131_; lean_object* v___x_2153_; 
lean_inc_ref(v_e_2114_);
v___x_2153_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2114_, v_a_2116_);
if (lean_ptr_tag(v___x_2153_) == 0)
{
lean_object* v_a_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2252_; 
v_a_2154_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2252_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2252_ == 0)
{
v___x_2156_ = v___x_2153_;
v_isShared_2157_ = v_isSharedCheck_2252_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_a_2154_);
lean_dec(v___x_2153_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2252_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
lean_object* v___x_2158_; uint8_t v___x_2159_; 
v___x_2158_ = l_Lean_Expr_cleanupAnnotations(v_a_2154_);
lean_dec(v_a_2154_);
v___x_2159_ = l_Lean_Expr_isApp(v___x_2158_);
if (v___x_2159_ == 0)
{
lean_dec_ref(v___x_2158_);
lean_del_object(v___x_2156_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2160_; uint8_t v___x_2161_; 
v___x_2160_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2158_);
v___x_2161_ = l_Lean_Expr_isApp(v___x_2160_);
if (v___x_2161_ == 0)
{
lean_dec_ref(v___x_2160_);
lean_dec_ref(v___x_2158_);
lean_del_object(v___x_2156_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2162_; uint8_t v___x_2163_; 
v___x_2162_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2160_);
v___x_2163_ = l_Lean_Expr_isApp(v___x_2162_);
if (v___x_2163_ == 0)
{
lean_dec_ref(v___x_2162_);
lean_dec_ref(v___x_2160_);
lean_dec_ref(v___x_2158_);
lean_del_object(v___x_2156_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2164_; lean_object* v___x_2165_; uint8_t v___x_2166_; 
v___x_2164_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2162_);
lean_dec_ref(v___x_2162_);
v___x_2165_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_2166_ = l_Lean_Expr_isConstOf(v___x_2164_, v___x_2165_);
if (v___x_2166_ == 0)
{
uint8_t v___x_2167_; 
lean_del_object(v___x_2156_);
v___x_2167_ = l_Lean_Expr_isApp(v___x_2164_);
if (v___x_2167_ == 0)
{
lean_dec_ref(v___x_2164_);
lean_dec_ref(v___x_2160_);
lean_dec_ref(v___x_2158_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2168_; uint8_t v___x_2169_; 
v___x_2168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2164_);
lean_dec_ref(v___x_2164_);
v___x_2169_ = l_Lean_Expr_isApp(v___x_2168_);
if (v___x_2169_ == 0)
{
lean_dec_ref(v___x_2168_);
lean_dec_ref(v___x_2160_);
lean_dec_ref(v___x_2158_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2170_; uint8_t v___x_2171_; 
v___x_2170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2168_);
lean_dec_ref(v___x_2168_);
v___x_2171_ = l_Lean_Expr_isApp(v___x_2170_);
if (v___x_2171_ == 0)
{
lean_dec_ref(v___x_2170_);
lean_dec_ref(v___x_2160_);
lean_dec_ref(v___x_2158_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v_arg_2172_; lean_object* v_arg_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; uint8_t v___x_2176_; 
v_arg_2172_ = lean_ctor_get(v___x_2158_, 1);
lean_inc_ref(v_arg_2172_);
lean_dec_ref(v___x_2158_);
v_arg_2173_ = lean_ctor_get(v___x_2160_, 1);
lean_inc_ref(v_arg_2173_);
lean_dec_ref(v___x_2160_);
v___x_2174_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2170_);
lean_dec_ref(v___x_2170_);
v___x_2175_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_2176_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2175_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; uint8_t v___x_2178_; 
v___x_2177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_2178_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2177_);
if (v___x_2178_ == 0)
{
lean_object* v___x_2179_; uint8_t v___x_2180_; 
v___x_2179_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_2180_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2179_);
if (v___x_2180_ == 0)
{
lean_object* v___x_2181_; uint8_t v___x_2182_; 
v___x_2181_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_2182_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2181_);
if (v___x_2182_ == 0)
{
lean_object* v___x_2183_; uint8_t v___x_2184_; 
v___x_2183_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_2184_ = l_Lean_Expr_isConstOf(v___x_2174_, v___x_2183_);
lean_dec_ref(v___x_2174_);
if (v___x_2184_ == 0)
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
v___y_2128_ = v_a_2115_;
v___y_2129_ = v_a_2116_;
v___y_2130_ = v_a_2117_;
v___y_2131_ = v_a_2118_;
goto v___jp_2127_;
}
else
{
lean_object* v___x_2185_; 
lean_dec_ref(v_e_2114_);
lean_inc_ref(v_arg_2173_);
v___x_2185_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2173_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2185_) == 0)
{
lean_object* v_a_2186_; lean_object* v___x_2187_; 
v_a_2186_ = lean_ctor_get(v___x_2185_, 0);
lean_inc(v_a_2186_);
lean_dec_ref_known(v___x_2185_, 1);
lean_inc_ref(v_arg_2172_);
v___x_2187_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2172_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2187_) == 0)
{
lean_object* v_a_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2197_; 
v_a_2188_ = lean_ctor_get(v___x_2187_, 0);
v_isSharedCheck_2197_ = !lean_is_exclusive(v___x_2187_);
if (v_isSharedCheck_2197_ == 0)
{
v___x_2190_ = v___x_2187_;
v_isShared_2191_ = v_isSharedCheck_2197_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_a_2188_);
lean_dec(v___x_2187_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2197_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2195_; 
v___x_2192_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10);
v___x_2193_ = l_Lean_mkApp4(v___x_2192_, v_arg_2173_, v_arg_2172_, v_a_2186_, v_a_2188_);
if (v_isShared_2191_ == 0)
{
lean_ctor_set(v___x_2190_, 0, v___x_2193_);
v___x_2195_ = v___x_2190_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2193_);
v___x_2195_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
return v___x_2195_;
}
}
}
else
{
lean_dec(v_a_2186_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2187_;
}
}
else
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2185_;
}
}
}
else
{
lean_object* v___x_2198_; 
lean_dec_ref(v___x_2174_);
lean_dec_ref(v_e_2114_);
lean_inc_ref(v_arg_2173_);
v___x_2198_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2173_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2198_) == 0)
{
lean_object* v_a_2199_; lean_object* v___x_2200_; 
v_a_2199_ = lean_ctor_get(v___x_2198_, 0);
lean_inc(v_a_2199_);
lean_dec_ref_known(v___x_2198_, 1);
lean_inc_ref(v_arg_2172_);
v___x_2200_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2172_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2200_) == 0)
{
lean_object* v_a_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2210_; 
v_a_2201_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2203_ = v___x_2200_;
v_isShared_2204_ = v_isSharedCheck_2210_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_a_2201_);
lean_dec(v___x_2200_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2210_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2205_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13);
v___x_2206_ = l_Lean_mkApp4(v___x_2205_, v_arg_2173_, v_arg_2172_, v_a_2199_, v_a_2201_);
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2206_);
v___x_2208_ = v___x_2203_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v___x_2206_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
else
{
lean_dec(v_a_2199_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2200_;
}
}
else
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2198_;
}
}
}
else
{
lean_object* v___x_2211_; 
lean_dec_ref(v___x_2174_);
lean_dec_ref(v_e_2114_);
lean_inc_ref(v_arg_2173_);
v___x_2211_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2173_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2211_) == 0)
{
lean_object* v_a_2212_; lean_object* v___x_2213_; 
v_a_2212_ = lean_ctor_get(v___x_2211_, 0);
lean_inc(v_a_2212_);
lean_dec_ref_known(v___x_2211_, 1);
lean_inc_ref(v_arg_2172_);
v___x_2213_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2172_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2213_) == 0)
{
lean_object* v_a_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2223_; 
v_a_2214_ = lean_ctor_get(v___x_2213_, 0);
v_isSharedCheck_2223_ = !lean_is_exclusive(v___x_2213_);
if (v_isSharedCheck_2223_ == 0)
{
v___x_2216_ = v___x_2213_;
v_isShared_2217_ = v_isSharedCheck_2223_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_a_2214_);
lean_dec(v___x_2213_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2223_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2221_; 
v___x_2218_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16);
v___x_2219_ = l_Lean_mkApp4(v___x_2218_, v_arg_2173_, v_arg_2172_, v_a_2212_, v_a_2214_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 0, v___x_2219_);
v___x_2221_ = v___x_2216_;
goto v_reusejp_2220_;
}
else
{
lean_object* v_reuseFailAlloc_2222_; 
v_reuseFailAlloc_2222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2222_, 0, v___x_2219_);
v___x_2221_ = v_reuseFailAlloc_2222_;
goto v_reusejp_2220_;
}
v_reusejp_2220_:
{
return v___x_2221_;
}
}
}
else
{
lean_dec(v_a_2212_);
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2213_;
}
}
else
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2211_;
}
}
}
else
{
lean_object* v___x_2224_; 
lean_dec_ref(v___x_2174_);
lean_dec_ref(v_e_2114_);
lean_inc_ref(v_arg_2173_);
v___x_2224_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2173_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2224_) == 0)
{
lean_object* v_a_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2234_; 
v_a_2225_ = lean_ctor_get(v___x_2224_, 0);
v_isSharedCheck_2234_ = !lean_is_exclusive(v___x_2224_);
if (v_isSharedCheck_2234_ == 0)
{
v___x_2227_ = v___x_2224_;
v_isShared_2228_ = v_isSharedCheck_2234_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_a_2225_);
lean_dec(v___x_2224_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2234_;
goto v_resetjp_2226_;
}
v_resetjp_2226_:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2232_; 
v___x_2229_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19);
v___x_2230_ = l_Lean_mkApp3(v___x_2229_, v_arg_2173_, v_arg_2172_, v_a_2225_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set(v___x_2227_, 0, v___x_2230_);
v___x_2232_ = v___x_2227_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v___x_2230_);
v___x_2232_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
return v___x_2232_;
}
}
}
else
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2224_;
}
}
}
else
{
lean_object* v___x_2235_; 
lean_dec_ref(v___x_2174_);
lean_dec_ref(v_e_2114_);
lean_inc_ref(v_arg_2173_);
v___x_2235_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_2173_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_);
if (lean_ptr_tag(v___x_2235_) == 0)
{
lean_object* v_a_2236_; lean_object* v___x_2238_; uint8_t v_isShared_2239_; uint8_t v_isSharedCheck_2245_; 
v_a_2236_ = lean_ctor_get(v___x_2235_, 0);
v_isSharedCheck_2245_ = !lean_is_exclusive(v___x_2235_);
if (v_isSharedCheck_2245_ == 0)
{
v___x_2238_ = v___x_2235_;
v_isShared_2239_ = v_isSharedCheck_2245_;
goto v_resetjp_2237_;
}
else
{
lean_inc(v_a_2236_);
lean_dec(v___x_2235_);
v___x_2238_ = lean_box(0);
v_isShared_2239_ = v_isSharedCheck_2245_;
goto v_resetjp_2237_;
}
v_resetjp_2237_:
{
lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2243_; 
v___x_2240_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22);
v___x_2241_ = l_Lean_mkApp3(v___x_2240_, v_arg_2173_, v_arg_2172_, v_a_2236_);
if (v_isShared_2239_ == 0)
{
lean_ctor_set(v___x_2238_, 0, v___x_2241_);
v___x_2243_ = v___x_2238_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2241_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
}
else
{
lean_dec_ref(v_arg_2173_);
lean_dec_ref(v_arg_2172_);
return v___x_2235_;
}
}
}
}
}
}
else
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2250_; 
lean_dec_ref(v___x_2164_);
lean_dec_ref(v___x_2160_);
lean_dec_ref(v___x_2158_);
v___x_2246_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25);
v___x_2247_ = l_Lean_eagerReflBoolTrue;
v___x_2248_ = l_Lean_mkAppB(v___x_2246_, v_e_2114_, v___x_2247_);
if (v_isShared_2157_ == 0)
{
lean_ctor_set(v___x_2156_, 0, v___x_2248_);
v___x_2250_ = v___x_2156_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2248_);
v___x_2250_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
return v___x_2250_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_2114_);
return v___x_2153_;
}
v___jp_2120_:
{
lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2125_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3);
v___x_2126_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(v___x_2125_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_);
return v___x_2126_;
}
v___jp_2127_:
{
lean_object* v___x_2132_; 
v___x_2132_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2114_, v___y_2129_);
if (lean_ptr_tag(v___x_2132_) == 0)
{
lean_object* v_a_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2152_; 
v_a_2133_ = lean_ctor_get(v___x_2132_, 0);
v_isSharedCheck_2152_ = !lean_is_exclusive(v___x_2132_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2135_ = v___x_2132_;
v_isShared_2136_ = v_isSharedCheck_2152_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_a_2133_);
lean_dec(v___x_2132_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2152_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v___x_2137_; uint8_t v___x_2138_; 
v___x_2137_ = l_Lean_Expr_cleanupAnnotations(v_a_2133_);
lean_dec(v_a_2133_);
v___x_2138_ = l_Lean_Expr_isApp(v___x_2137_);
if (v___x_2138_ == 0)
{
lean_dec_ref(v___x_2137_);
lean_del_object(v___x_2135_);
v___y_2121_ = v___y_2128_;
v___y_2122_ = v___y_2129_;
v___y_2123_ = v___y_2130_;
v___y_2124_ = v___y_2131_;
goto v___jp_2120_;
}
else
{
lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2137_);
v___x_2140_ = l_Lean_Expr_isApp(v___x_2139_);
if (v___x_2140_ == 0)
{
lean_dec_ref(v___x_2139_);
lean_dec_ref(v___x_2137_);
lean_del_object(v___x_2135_);
v___y_2121_ = v___y_2128_;
v___y_2122_ = v___y_2129_;
v___y_2123_ = v___y_2130_;
v___y_2124_ = v___y_2131_;
goto v___jp_2120_;
}
else
{
lean_object* v___x_2141_; uint8_t v___x_2142_; 
v___x_2141_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2139_);
lean_dec_ref(v___x_2139_);
v___x_2142_ = l_Lean_Expr_isApp(v___x_2141_);
if (v___x_2142_ == 0)
{
lean_dec_ref(v___x_2141_);
lean_dec_ref(v___x_2137_);
lean_del_object(v___x_2135_);
v___y_2121_ = v___y_2128_;
v___y_2122_ = v___y_2129_;
v___y_2123_ = v___y_2130_;
v___y_2124_ = v___y_2131_;
goto v___jp_2120_;
}
else
{
lean_object* v___x_2143_; lean_object* v___x_2144_; uint8_t v___x_2145_; 
v___x_2143_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2141_);
lean_dec_ref(v___x_2141_);
v___x_2144_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_2145_ = l_Lean_Expr_isConstOf(v___x_2143_, v___x_2144_);
lean_dec_ref(v___x_2143_);
if (v___x_2145_ == 0)
{
lean_dec_ref(v___x_2137_);
lean_del_object(v___x_2135_);
v___y_2121_ = v___y_2128_;
v___y_2122_ = v___y_2129_;
v___y_2123_ = v___y_2130_;
v___y_2124_ = v___y_2131_;
goto v___jp_2120_;
}
else
{
lean_object* v_arg_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2150_; 
v_arg_2146_ = lean_ctor_get(v___x_2137_, 1);
lean_inc_ref(v_arg_2146_);
lean_dec_ref(v___x_2137_);
v___x_2147_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7);
v___x_2148_ = l_Lean_Expr_app___override(v___x_2147_, v_arg_2146_);
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 0, v___x_2148_);
v___x_2150_ = v___x_2135_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2148_);
v___x_2150_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
return v___x_2150_;
}
}
}
}
}
}
}
else
{
return v___x_2132_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___boxed(lean_object* v_e_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_e_2253_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_);
lean_dec(v_a_2257_);
lean_dec_ref(v_a_2256_);
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(lean_object* v_e_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_){
_start:
{
lean_object* v___x_2266_; 
lean_inc_ref(v_e_2260_);
v___x_2266_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_e_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
if (lean_ptr_tag(v___x_2266_) == 0)
{
lean_object* v_a_2267_; lean_object* v___x_2269_; uint8_t v_isShared_2270_; uint8_t v_isSharedCheck_2294_; 
v_a_2267_ = lean_ctor_get(v___x_2266_, 0);
v_isSharedCheck_2294_ = !lean_is_exclusive(v___x_2266_);
if (v_isSharedCheck_2294_ == 0)
{
v___x_2269_ = v___x_2266_;
v_isShared_2270_ = v_isSharedCheck_2294_;
goto v_resetjp_2268_;
}
else
{
lean_inc(v_a_2267_);
lean_dec(v___x_2266_);
v___x_2269_ = lean_box(0);
v_isShared_2270_ = v_isSharedCheck_2294_;
goto v_resetjp_2268_;
}
v_resetjp_2268_:
{
uint8_t v___x_2271_; 
v___x_2271_ = lean_unbox(v_a_2267_);
lean_dec(v_a_2267_);
if (v___x_2271_ == 0)
{
lean_object* v___x_2272_; lean_object* v___x_2274_; 
lean_dec_ref(v_e_2260_);
v___x_2272_ = lean_box(0);
if (v_isShared_2270_ == 0)
{
lean_ctor_set(v___x_2269_, 0, v___x_2272_);
v___x_2274_ = v___x_2269_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v___x_2272_);
v___x_2274_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
return v___x_2274_;
}
}
else
{
lean_object* v___x_2276_; 
lean_del_object(v___x_2269_);
v___x_2276_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_e_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
if (lean_ptr_tag(v___x_2276_) == 0)
{
lean_object* v_a_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2285_; 
v_a_2277_ = lean_ctor_get(v___x_2276_, 0);
v_isSharedCheck_2285_ = !lean_is_exclusive(v___x_2276_);
if (v_isSharedCheck_2285_ == 0)
{
v___x_2279_ = v___x_2276_;
v_isShared_2280_ = v_isSharedCheck_2285_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_a_2277_);
lean_dec(v___x_2276_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2285_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2281_; lean_object* v___x_2283_; 
v___x_2281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2281_, 0, v_a_2277_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 0, v___x_2281_);
v___x_2283_ = v___x_2279_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2284_; 
v_reuseFailAlloc_2284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2284_, 0, v___x_2281_);
v___x_2283_ = v_reuseFailAlloc_2284_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
return v___x_2283_;
}
}
}
else
{
lean_object* v_a_2286_; lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2293_; 
v_a_2286_ = lean_ctor_get(v___x_2276_, 0);
v_isSharedCheck_2293_ = !lean_is_exclusive(v___x_2276_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2288_ = v___x_2276_;
v_isShared_2289_ = v_isSharedCheck_2293_;
goto v_resetjp_2287_;
}
else
{
lean_inc(v_a_2286_);
lean_dec(v___x_2276_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2293_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v___x_2291_; 
if (v_isShared_2289_ == 0)
{
v___x_2291_ = v___x_2288_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_a_2286_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
}
}
else
{
lean_object* v_a_2295_; lean_object* v___x_2297_; uint8_t v_isShared_2298_; uint8_t v_isSharedCheck_2302_; 
lean_dec_ref(v_e_2260_);
v_a_2295_ = lean_ctor_get(v___x_2266_, 0);
v_isSharedCheck_2302_ = !lean_is_exclusive(v___x_2266_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_2297_ = v___x_2266_;
v_isShared_2298_ = v_isSharedCheck_2302_;
goto v_resetjp_2296_;
}
else
{
lean_inc(v_a_2295_);
lean_dec(v___x_2266_);
v___x_2297_ = lean_box(0);
v_isShared_2298_ = v_isSharedCheck_2302_;
goto v_resetjp_2296_;
}
v_resetjp_2296_:
{
lean_object* v___x_2300_; 
if (v_isShared_2298_ == 0)
{
v___x_2300_ = v___x_2297_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v_a_2295_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg___boxed(lean_object* v_e_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_){
_start:
{
lean_object* v_res_2309_; 
v_res_2309_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(v_e_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
lean_dec(v_a_2307_);
lean_dec_ref(v_a_2306_);
lean_dec(v_a_2305_);
lean_dec_ref(v_a_2304_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f(lean_object* v_e_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v___x_2322_; 
v___x_2322_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(v_e_2310_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___boxed(lean_object* v_e_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f(v_e_2323_, v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_);
lean_dec(v_a_2333_);
lean_dec_ref(v_a_2332_);
lean_dec(v_a_2331_);
lean_dec_ref(v_a_2330_);
lean_dec(v_a_2329_);
lean_dec_ref(v_a_2328_);
lean_dec(v_a_2327_);
lean_dec_ref(v_a_2326_);
lean_dec(v_a_2325_);
lean_dec(v_a_2324_);
return v_res_2335_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2(void){
_start:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2341_ = lean_box(0);
v___x_2342_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1));
v___x_2343_ = l_Lean_mkConst(v___x_2342_, v___x_2341_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(lean_object* v_e_2344_, lean_object* v_x_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2357_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_2358_ = l_Lean_Expr_isAppOf(v_e_2344_, v___x_2357_);
if (v___x_2358_ == 0)
{
lean_object* v___x_2359_; uint8_t v___x_2360_; 
v___x_2359_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_2360_ = l_Lean_Expr_isAppOf(v_e_2344_, v___x_2359_);
if (v___x_2360_ == 0)
{
lean_object* v___x_2361_; 
lean_inc_ref(v_e_2344_);
v___x_2361_ = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(v_e_2344_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
if (lean_ptr_tag(v___x_2361_) == 0)
{
lean_object* v_a_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2386_; 
v_a_2362_ = lean_ctor_get(v___x_2361_, 0);
v_isSharedCheck_2386_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2364_ = v___x_2361_;
v_isShared_2365_ = v_isSharedCheck_2386_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_a_2362_);
lean_dec(v___x_2361_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2386_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
if (lean_obj_tag(v_a_2362_) == 1)
{
lean_object* v_val_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2381_; 
lean_del_object(v___x_2364_);
v_val_2366_ = lean_ctor_get(v_a_2362_, 0);
v_isSharedCheck_2381_ = !lean_is_exclusive(v_a_2362_);
if (v_isSharedCheck_2381_ == 0)
{
v___x_2368_ = v_a_2362_;
v_isShared_2369_ = v_isSharedCheck_2381_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_val_2366_);
lean_dec(v_a_2362_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2381_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2376_; 
v___x_2370_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2);
v___x_2371_ = l_Lean_mkAppB(v___x_2370_, v_e_2344_, v_val_2366_);
v___x_2372_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6);
v___x_2373_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8);
v___x_2374_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2374_, 0, v___x_2372_);
lean_ctor_set(v___x_2374_, 1, v_x_2345_);
lean_ctor_set(v___x_2374_, 2, v___x_2373_);
if (v_isShared_2369_ == 0)
{
lean_ctor_set_tag(v___x_2368_, 6);
lean_ctor_set(v___x_2368_, 0, v___x_2371_);
v___x_2376_ = v___x_2368_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2380_; 
v_reuseFailAlloc_2380_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2380_, 0, v___x_2371_);
v___x_2376_ = v_reuseFailAlloc_2380_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; 
v___x_2377_ = lean_box(0);
v___x_2378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2378_, 0, v___x_2374_);
lean_ctor_set(v___x_2378_, 1, v___x_2376_);
lean_ctor_set(v___x_2378_, 2, v___x_2377_);
v___x_2379_ = lean_grind_cutsat_assert_le(v___x_2378_, v_a_2346_, v_a_2347_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
return v___x_2379_;
}
}
}
else
{
lean_object* v___x_2382_; lean_object* v___x_2384_; 
lean_dec(v_a_2362_);
lean_dec(v_x_2345_);
lean_dec_ref(v_e_2344_);
v___x_2382_ = lean_box(0);
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 0, v___x_2382_);
v___x_2384_ = v___x_2364_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2382_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
}
}
else
{
lean_object* v_a_2387_; lean_object* v___x_2389_; uint8_t v_isShared_2390_; uint8_t v_isSharedCheck_2394_; 
lean_dec(v_x_2345_);
lean_dec_ref(v_e_2344_);
v_a_2387_ = lean_ctor_get(v___x_2361_, 0);
v_isSharedCheck_2394_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2394_ == 0)
{
v___x_2389_ = v___x_2361_;
v_isShared_2390_ = v_isSharedCheck_2394_;
goto v_resetjp_2388_;
}
else
{
lean_inc(v_a_2387_);
lean_dec(v___x_2361_);
v___x_2389_ = lean_box(0);
v_isShared_2390_ = v_isSharedCheck_2394_;
goto v_resetjp_2388_;
}
v_resetjp_2388_:
{
lean_object* v___x_2392_; 
if (v_isShared_2390_ == 0)
{
v___x_2392_ = v___x_2389_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v_a_2387_);
v___x_2392_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
return v___x_2392_;
}
}
}
}
else
{
lean_object* v___x_2395_; lean_object* v___x_2396_; 
lean_dec(v_x_2345_);
lean_dec_ref(v_e_2344_);
v___x_2395_ = lean_box(0);
v___x_2396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
return v___x_2396_;
}
}
else
{
lean_object* v___x_2397_; lean_object* v___x_2398_; 
lean_dec(v_x_2345_);
lean_dec_ref(v_e_2344_);
v___x_2397_ = lean_box(0);
v___x_2398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2397_);
return v___x_2398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___boxed(lean_object* v_e_2399_, lean_object* v_x_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_){
_start:
{
lean_object* v_res_2412_; 
v_res_2412_ = l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(v_e_2399_, v_x_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
lean_dec(v_a_2410_);
lean_dec_ref(v_a_2409_);
lean_dec(v_a_2408_);
lean_dec_ref(v_a_2407_);
lean_dec(v_a_2406_);
lean_dec_ref(v_a_2405_);
lean_dec(v_a_2404_);
lean_dec_ref(v_a_2403_);
lean_dec(v_a_2402_);
lean_dec(v_a_2401_);
return v_res_2412_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte = _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* initialize_Init_Data_Int_OfNat(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_OfNat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat(builtin);
}
#ifdef __cplusplus
}
#endif
