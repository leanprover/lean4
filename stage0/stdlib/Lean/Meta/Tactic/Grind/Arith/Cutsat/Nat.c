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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1_spec__2(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toPoly"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(219, 60, 236, 27, 19, 252, 65, 16)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(200, 134, 248, 74, 100, 20, 67, 14)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(lean_object* v_e_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
lean_object* v___y_291_; uint8_t v___y_292_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_280_, v_a_288_);
v___y_291_ = _res.v0;
v___y_292_ = _res.v1;
}
if (v___y_292_ == 0)
{
lean_object* v_natToIntMap_293_; lean_object* v___x_294_; 
v_natToIntMap_293_ = lean_ctor_get(v___y_291_, 3);
lean_inc_ref(v_natToIntMap_293_);
lean_dec(v___y_291_);
v___x_294_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(v_natToIntMap_293_, v_e_279_);
lean_dec_ref(v_natToIntMap_293_);
if (lean_obj_tag(v___x_294_) == 1)
{
lean_object* v_val_295_; uint8_t v_tag_296_; 
lean_dec_ref(v_e_279_);
v_val_295_ = lean_ctor_get(v___x_294_, 0);
lean_inc(v_val_295_);
lean_dec_ref_known(v___x_294_, 1);
v_tag_296_ = 0;
struct lean_results_1 _res = {v_val_295_, v_tag_296_};
return _res;
}
else
{
lean_object* v___x_297_; lean_object* v___y_298_; uint8_t v___y_299_; 
lean_dec(v___x_294_);
lean_inc_ref(v_e_279_);
v___x_297_ = l_Lean_mkIntNatCast(v_e_279_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_297_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
lean_object* v___x_300_; lean_object* v___f_301_; lean_object* v___x_302_; lean_object* v___y_303_; uint8_t v___y_304_; 
lean_inc(v___y_298_);
v___x_300_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl(v___y_298_);
lean_inc_ref(v___x_300_);
lean_inc_ref(v_e_279_);
v___f_301_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___lam__0), 3, 2);
lean_closure_set(v___f_301_, 0, v_e_279_);
lean_closure_set(v___f_301_, 1, v___x_300_);
v___x_302_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_302_, v___f_301_, v_a_280_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
lean_object* v___y_305_; uint8_t v___y_306_; 
lean_dec(v___y_303_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_279_, v_a_280_);
v___y_305_ = _res.v0;
v___y_306_ = _res.v1;
}
if (v___y_306_ == 0)
{
lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_307_ = lean_box(0);
v___x_308_ = lean_grind_internalize(v___y_298_, v___y_305_, v___x_307_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
if (lean_ptr_tag(v___x_308_) == 0)
{
lean_object* v___y_309_; uint8_t v___y_310_; 
lean_dec_ref_known(v___x_308_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_302_, v_e_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_309_ = _res.v0;
v___y_310_ = _res.v1;
}
if (v___y_310_ == 0)
{
uint8_t v_tag_311_; 
lean_dec(v___y_309_);
v_tag_311_ = 0;
struct lean_results_1 _res = {v___x_300_, v_tag_311_};
return _res;
}
else
{
uint8_t v_tag_312_; 
lean_dec_ref(v___x_300_);
v_tag_312_ = 1;
struct lean_results_1 _res = {v___y_309_, v_tag_312_};
return _res;
}
}
else
{
lean_object* v_a_313_; uint8_t v_tag_314_; 
lean_dec_ref(v___x_300_);
lean_dec_ref(v_e_279_);
v_a_313_ = lean_ctor_get(v___x_308_, 0);
lean_inc(v_a_313_);
lean_dec_ref_known(v___x_308_, 1);
v_tag_314_ = 1;
struct lean_results_1 _res = {v_a_313_, v_tag_314_};
return _res;
}
}
else
{
uint8_t v_tag_315_; 
lean_dec_ref(v___x_300_);
lean_dec(v___y_298_);
lean_dec_ref(v_e_279_);
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_305_, v_tag_315_};
return _res;
}
}
else
{
uint8_t v_tag_316_; 
lean_dec_ref(v___x_300_);
lean_dec(v___y_298_);
lean_dec_ref(v_e_279_);
v_tag_316_ = 1;
struct lean_results_1 _res = {v___y_303_, v_tag_316_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
lean_dec_ref(v_e_279_);
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_317_};
return _res;
}
}
}
else
{
uint8_t v_tag_318_; 
lean_dec_ref(v_e_279_);
v_tag_318_ = 1;
struct lean_results_1 _res = {v___y_291_, v_tag_318_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar___boxed(lean_object* v_e_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_){
_start:
{
lean_object* v_res_331_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v_e_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec(v_a_320_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0(lean_object* v_00_u03b2_332_, lean_object* v_x_333_, lean_object* v_x_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___redArg(v_x_333_, v_x_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0___boxed(lean_object* v_00_u03b2_336_, lean_object* v_x_337_, lean_object* v_x_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0(v_00_u03b2_336_, v_x_337_, v_x_338_);
lean_dec_ref(v_x_338_);
lean_dec_ref(v_x_337_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1(lean_object* v_00_u03b2_340_, lean_object* v_x_341_, lean_object* v_x_342_, lean_object* v_x_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1___redArg(v_x_341_, v_x_342_, v_x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0(lean_object* v_00_u03b2_345_, lean_object* v_x_346_, size_t v_x_347_, lean_object* v_x_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___redArg(v_x_346_, v_x_347_, v_x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_350_, lean_object* v_x_351_, lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
size_t v_x_7858__boxed_354_; lean_object* v_res_355_; 
v_x_7858__boxed_354_ = lean_unbox_usize(v_x_352_);
lean_dec(v_x_352_);
v_res_355_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0(v_00_u03b2_350_, v_x_351_, v_x_7858__boxed_354_, v_x_353_);
lean_dec_ref(v_x_353_);
lean_dec_ref(v_x_351_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2(lean_object* v_00_u03b2_356_, lean_object* v_x_357_, size_t v_x_358_, size_t v_x_359_, lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___redArg(v_x_357_, v_x_358_, v_x_359_, v_x_360_, v_x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_363_, lean_object* v_x_364_, lean_object* v_x_365_, lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_x_368_){
_start:
{
size_t v_x_7869__boxed_369_; size_t v_x_7870__boxed_370_; lean_object* v_res_371_; 
v_x_7869__boxed_369_ = lean_unbox_usize(v_x_365_);
lean_dec(v_x_365_);
v_x_7870__boxed_370_ = lean_unbox_usize(v_x_366_);
lean_dec(v_x_366_);
v_res_371_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2(v_00_u03b2_363_, v_x_364_, v_x_7869__boxed_369_, v_x_7870__boxed_370_, v_x_367_, v_x_368_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_372_, lean_object* v_keys_373_, lean_object* v_vals_374_, lean_object* v_heq_375_, lean_object* v_k_376_, lean_object* v_miss_377_, size_t v_i_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___redArg(v_keys_373_, v_vals_374_, v_k_376_, v_miss_377_, v_i_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_380_, lean_object* v_keys_381_, lean_object* v_vals_382_, lean_object* v_heq_383_, lean_object* v_k_384_, lean_object* v_miss_385_, lean_object* v_i_386_){
_start:
{
size_t v_i_boxed_387_; lean_object* v_res_388_; 
v_i_boxed_387_ = lean_unbox_usize(v_i_386_);
lean_dec(v_i_386_);
v_res_388_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__0_spec__0_spec__1(v_00_u03b2_380_, v_keys_381_, v_vals_382_, v_heq_383_, v_k_384_, v_miss_385_, v_i_boxed_387_);
lean_dec(v_miss_385_);
lean_dec_ref(v_k_384_);
lean_dec_ref(v_vals_382_);
lean_dec_ref(v_keys_381_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_389_, lean_object* v_n_390_, lean_object* v_k_391_, lean_object* v_v_392_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4___redArg(v_n_390_, v_k_391_, v_v_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_394_, size_t v_depth_395_, lean_object* v_keys_396_, lean_object* v_vals_397_, lean_object* v_heq_398_, lean_object* v_i_399_, lean_object* v_entries_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___redArg(v_depth_395_, v_keys_396_, v_vals_397_, v_i_399_, v_entries_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_402_, lean_object* v_depth_403_, lean_object* v_keys_404_, lean_object* v_vals_405_, lean_object* v_heq_406_, lean_object* v_i_407_, lean_object* v_entries_408_){
_start:
{
size_t v_depth_boxed_409_; lean_object* v_res_410_; 
v_depth_boxed_409_ = lean_unbox_usize(v_depth_403_);
lean_dec(v_depth_403_);
v_res_410_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__5(v_00_u03b2_402_, v_depth_boxed_409_, v_keys_404_, v_vals_405_, v_heq_406_, v_i_407_, v_entries_408_);
lean_dec_ref(v_vals_405_);
lean_dec_ref(v_keys_404_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_411_, lean_object* v_x_412_, lean_object* v_x_413_, lean_object* v_x_414_, lean_object* v_x_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_mkNatVar_spec__1_spec__2_spec__4_spec__5___redArg(v_x_412_, v_x_413_, v_x_414_, v_x_415_);
return v___x_416_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_420_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl___closed__4);
v___x_421_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__1));
v___x_422_ = l_Lean_mkConst(v___x_421_, v___x_420_);
return v___x_422_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_423_ = l_Lean_Int_mkType;
v___x_424_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__2);
v___x_425_ = l_Lean_Expr_app___override(v___x_424_, v___x_423_);
return v___x_425_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte(void){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_intIte___closed__3);
return v___x_426_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(lean_object* v_e_427_, lean_object* v_e_x27_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v___y_440_; uint8_t v___y_441_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_e_x27_428_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_object* v___y_442_; uint8_t v___y_443_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_427_, v_a_429_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_444_ = lean_box(0);
lean_inc(v___y_440_);
v___x_445_ = lean_grind_internalize(v___y_440_, v___y_442_, v___x_444_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
if (lean_ptr_tag(v___x_445_) == 0)
{
uint8_t v_tag_446_; 
lean_dec_ref_known(v___x_445_, 1);
v_tag_446_ = 0;
struct lean_results_1 _res = {v___y_440_, v_tag_446_};
return _res;
}
else
{
lean_object* v_a_447_; uint8_t v_tag_448_; 
lean_dec(v___y_440_);
v_a_447_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v___x_445_, 1);
v_tag_448_ = 1;
struct lean_results_1 _res = {v_a_447_, v_tag_448_};
return _res;
}
}
else
{
uint8_t v_tag_449_; 
lean_dec(v___y_440_);
v_tag_449_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_449_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage___boxed(lean_object* v_e_450_, lean_object* v_e_x27_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_450_, v_e_x27_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
lean_dec(v_a_455_);
lean_dec_ref(v_a_454_);
lean_dec(v_a_453_);
lean_dec(v_a_452_);
lean_dec_ref(v_e_450_);
return v_res_463_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_471_ = lean_box(0);
v___x_472_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__3));
v___x_473_ = l_Lean_mkConst(v___x_472_, v___x_471_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0(lean_object* v_e_474_, lean_object* v_toPure_475_, lean_object* v_toVar_476_, lean_object* v_____do__lift_477_){
_start:
{
if (lean_obj_tag(v_____do__lift_477_) == 1)
{
lean_object* v_val_478_; lean_object* v___x_479_; lean_object* v_h_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
lean_dec(v_toVar_476_);
v_val_478_ = lean_ctor_get(v_____do__lift_477_, 0);
lean_inc(v_val_478_);
lean_dec_ref_known(v_____do__lift_477_, 1);
v___x_479_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4);
v_h_480_ = l_Lean_Expr_app___override(v___x_479_, v_e_474_);
v___x_481_ = lean_nat_to_int(v_val_478_);
v___x_482_ = l_Lean_mkIntLit(v___x_481_);
lean_dec(v___x_481_);
v___x_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
lean_ctor_set(v___x_483_, 1, v_h_480_);
v___x_484_ = lean_apply_2(v_toPure_475_, lean_box(0), v___x_483_);
return v___x_484_;
}
else
{
lean_object* v___x_485_; 
lean_dec(v_____do__lift_477_);
lean_dec(v_toPure_475_);
v___x_485_ = lean_apply_1(v_toVar_476_, v_e_474_);
return v___x_485_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2(void){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_491_ = lean_box(0);
v___x_492_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__1));
v___x_493_ = l_Lean_mkConst(v___x_492_, v___x_491_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1(lean_object* v_arg_494_, lean_object* v_arg_495_, lean_object* v_fst_496_, lean_object* v_snd_497_, lean_object* v_toPure_498_, lean_object* v_____x_499_){
_start:
{
lean_object* v_fst_500_; lean_object* v_snd_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_512_; 
v_fst_500_ = lean_ctor_get(v_____x_499_, 0);
v_snd_501_ = lean_ctor_get(v_____x_499_, 1);
v_isSharedCheck_512_ = !lean_is_exclusive(v_____x_499_);
if (v_isSharedCheck_512_ == 0)
{
v___x_503_ = v_____x_499_;
v_isShared_504_ = v_isSharedCheck_512_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_snd_501_);
lean_inc(v_fst_500_);
lean_dec(v_____x_499_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_512_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; lean_object* v_h_506_; lean_object* v___x_507_; lean_object* v___x_509_; 
v___x_505_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2);
lean_inc(v_fst_500_);
lean_inc_ref(v_fst_496_);
v_h_506_ = l_Lean_mkApp6(v___x_505_, v_arg_494_, v_arg_495_, v_fst_496_, v_fst_500_, v_snd_497_, v_snd_501_);
v___x_507_ = l_Lean_mkIntAdd(v_fst_496_, v_fst_500_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 1, v_h_506_);
lean_ctor_set(v___x_503_, 0, v___x_507_);
v___x_509_ = v___x_503_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_h_506_);
v___x_509_ = v_reuseFailAlloc_511_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
lean_object* v___x_510_; 
v___x_510_ = lean_apply_2(v_toPure_498_, lean_box(0), v___x_509_);
return v___x_510_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7(lean_object* v_h_513_, lean_object* v_toPure_514_, lean_object* v_____do__lift_515_){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_516_, 0, v_____do__lift_515_);
lean_ctor_set(v___x_516_, 1, v_h_513_);
v___x_517_ = lean_apply_2(v_toPure_514_, lean_box(0), v___x_516_);
return v___x_517_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2(void){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_523_ = lean_box(0);
v___x_524_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__1));
v___x_525_ = l_Lean_mkConst(v___x_524_, v___x_523_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11(lean_object* v_arg_526_, lean_object* v_arg_527_, lean_object* v_fst_528_, lean_object* v_snd_529_, lean_object* v_toPure_530_, lean_object* v_image_531_, lean_object* v_e_532_, lean_object* v_toBind_533_, lean_object* v_____x_534_){
_start:
{
lean_object* v_fst_535_; lean_object* v_snd_536_; lean_object* v___x_537_; lean_object* v_h_538_; lean_object* v___f_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v_fst_535_ = lean_ctor_get(v_____x_534_, 0);
lean_inc_n(v_fst_535_, 2);
v_snd_536_ = lean_ctor_get(v_____x_534_, 1);
lean_inc(v_snd_536_);
lean_dec_ref(v_____x_534_);
v___x_537_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2);
lean_inc_ref(v_fst_528_);
v_h_538_ = l_Lean_mkApp6(v___x_537_, v_arg_526_, v_arg_527_, v_fst_528_, v_fst_535_, v_snd_529_, v_snd_536_);
v___f_539_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7), 3, 2);
lean_closure_set(v___f_539_, 0, v_h_538_);
lean_closure_set(v___f_539_, 1, v_toPure_530_);
v___x_540_ = l_Lean_mkIntMod(v_fst_528_, v_fst_535_);
v___x_541_ = lean_apply_2(v_image_531_, v_e_532_, v___x_540_);
v___x_542_ = lean_apply_4(v_toBind_533_, lean_box(0), lean_box(0), v___x_541_, v___f_539_);
return v___x_542_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2(void){
_start:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_548_ = lean_box(0);
v___x_549_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__1));
v___x_550_ = l_Lean_mkConst(v___x_549_, v___x_548_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6(lean_object* v_arg_551_, lean_object* v_arg_552_, lean_object* v_fst_553_, lean_object* v_snd_554_, lean_object* v_toPure_555_, lean_object* v_image_556_, lean_object* v_e_557_, lean_object* v_toBind_558_, lean_object* v_____x_559_){
_start:
{
lean_object* v_fst_560_; lean_object* v_snd_561_; lean_object* v___x_562_; lean_object* v_h_563_; lean_object* v___f_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v_fst_560_ = lean_ctor_get(v_____x_559_, 0);
lean_inc_n(v_fst_560_, 2);
v_snd_561_ = lean_ctor_get(v_____x_559_, 1);
lean_inc(v_snd_561_);
lean_dec_ref(v_____x_559_);
v___x_562_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2);
lean_inc_ref(v_fst_553_);
v_h_563_ = l_Lean_mkApp6(v___x_562_, v_arg_551_, v_arg_552_, v_fst_553_, v_fst_560_, v_snd_554_, v_snd_561_);
v___f_564_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7), 3, 2);
lean_closure_set(v___f_564_, 0, v_h_563_);
lean_closure_set(v___f_564_, 1, v_toPure_555_);
v___x_565_ = l_Lean_mkIntDiv(v_fst_553_, v_fst_560_);
v___x_566_ = lean_apply_2(v_image_556_, v_e_557_, v___x_565_);
v___x_567_ = lean_apply_4(v_toBind_558_, lean_box(0), lean_box(0), v___x_566_, v___f_564_);
return v___x_567_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2(void){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_573_ = lean_box(0);
v___x_574_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__1));
v___x_575_ = l_Lean_mkConst(v___x_574_, v___x_573_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13(lean_object* v_arg_576_, lean_object* v_arg_577_, lean_object* v_toPure_578_, lean_object* v_image_579_, lean_object* v_e_580_, lean_object* v_toBind_581_, lean_object* v_____x_582_){
_start:
{
lean_object* v_fst_583_; lean_object* v_snd_584_; lean_object* v___x_585_; lean_object* v_h_586_; lean_object* v___f_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v_fst_583_ = lean_ctor_get(v_____x_582_, 0);
lean_inc_n(v_fst_583_, 2);
v_snd_584_ = lean_ctor_get(v_____x_582_, 1);
lean_inc(v_snd_584_);
lean_dec_ref(v_____x_582_);
v___x_585_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2);
lean_inc_ref(v_arg_577_);
v_h_586_ = l_Lean_mkApp4(v___x_585_, v_arg_576_, v_arg_577_, v_fst_583_, v_snd_584_);
v___f_587_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__7), 3, 2);
lean_closure_set(v___f_587_, 0, v_h_586_);
lean_closure_set(v___f_587_, 1, v_toPure_578_);
v___x_588_ = l_Lean_mkIntPowNat(v_fst_583_, v_arg_577_);
v___x_589_ = lean_apply_2(v_image_579_, v_e_580_, v___x_588_);
v___x_590_ = lean_apply_4(v_toBind_581_, lean_box(0), lean_box(0), v___x_589_, v___f_587_);
return v___x_590_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2(void){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_596_ = lean_box(0);
v___x_597_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__1));
v___x_598_ = l_Lean_mkConst(v___x_597_, v___x_596_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4(lean_object* v_arg_599_, lean_object* v_arg_600_, lean_object* v_fst_601_, lean_object* v_snd_602_, lean_object* v_toPure_603_, lean_object* v_____x_604_){
_start:
{
lean_object* v_fst_605_; lean_object* v_snd_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_617_; 
v_fst_605_ = lean_ctor_get(v_____x_604_, 0);
v_snd_606_ = lean_ctor_get(v_____x_604_, 1);
v_isSharedCheck_617_ = !lean_is_exclusive(v_____x_604_);
if (v_isSharedCheck_617_ == 0)
{
v___x_608_ = v_____x_604_;
v_isShared_609_ = v_isSharedCheck_617_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_snd_606_);
lean_inc(v_fst_605_);
lean_dec(v_____x_604_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_617_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v___x_610_; lean_object* v_h_611_; lean_object* v___x_612_; lean_object* v___x_614_; 
v___x_610_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2);
lean_inc(v_fst_605_);
lean_inc_ref(v_fst_601_);
v_h_611_ = l_Lean_mkApp6(v___x_610_, v_arg_599_, v_arg_600_, v_fst_601_, v_fst_605_, v_snd_602_, v_snd_606_);
v___x_612_ = l_Lean_mkIntMul(v_fst_601_, v_fst_605_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 1, v_h_611_);
lean_ctor_set(v___x_608_, 0, v___x_612_);
v___x_614_ = v___x_608_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_612_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_h_611_);
v___x_614_ = v_reuseFailAlloc_616_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
lean_object* v___x_615_; 
v___x_615_ = lean_apply_2(v_toPure_603_, lean_box(0), v___x_614_);
return v___x_615_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3(lean_object* v_toVar_648_, lean_object* v_e_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_image_652_, lean_object* v_arg_653_, lean_object* v_toBind_654_, lean_object* v___f_655_, uint8_t v_____do__lift_656_){
_start:
{
if (v_____do__lift_656_ == 0)
{
lean_object* v___x_657_; 
lean_dec(v___f_655_);
lean_dec(v_toBind_654_);
lean_dec_ref(v_arg_653_);
lean_dec(v_image_652_);
lean_dec(v_inst_651_);
lean_dec_ref(v_inst_650_);
v___x_657_ = lean_apply_1(v_toVar_648_, v_e_649_);
return v___x_657_;
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; 
lean_dec_ref(v_e_649_);
v___x_658_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_650_, v_inst_651_, v_toVar_648_, v_image_652_, v_arg_653_);
v___x_659_ = lean_apply_4(v_toBind_654_, lean_box(0), lean_box(0), v___x_658_, v___f_655_);
return v___x_659_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed(lean_object* v_toVar_660_, lean_object* v_e_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_image_664_, lean_object* v_arg_665_, lean_object* v_toBind_666_, lean_object* v___f_667_, lean_object* v_____do__lift_668_){
_start:
{
uint8_t v_____do__lift_1888__boxed_669_; lean_object* v_res_670_; 
v_____do__lift_1888__boxed_669_ = lean_unbox(v_____do__lift_668_);
v_res_670_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3(v_toVar_660_, v_e_661_, v_inst_662_, v_inst_663_, v_image_664_, v_arg_665_, v_toBind_666_, v___f_667_, v_____do__lift_1888__boxed_669_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__5(lean_object* v_arg_671_, lean_object* v_arg_672_, lean_object* v_toPure_673_, lean_object* v_inst_674_, lean_object* v_inst_675_, lean_object* v_toVar_676_, lean_object* v_image_677_, lean_object* v_toBind_678_, lean_object* v_____x_679_){
_start:
{
lean_object* v_fst_680_; lean_object* v_snd_681_; lean_object* v___f_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_fst_680_ = lean_ctor_get(v_____x_679_, 0);
lean_inc(v_fst_680_);
v_snd_681_ = lean_ctor_get(v_____x_679_, 1);
lean_inc(v_snd_681_);
lean_dec_ref(v_____x_679_);
lean_inc_ref(v_arg_672_);
v___f_682_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4), 6, 5);
lean_closure_set(v___f_682_, 0, v_arg_671_);
lean_closure_set(v___f_682_, 1, v_arg_672_);
lean_closure_set(v___f_682_, 2, v_fst_680_);
lean_closure_set(v___f_682_, 3, v_snd_681_);
lean_closure_set(v___f_682_, 4, v_toPure_673_);
v___x_683_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_674_, v_inst_675_, v_toVar_676_, v_image_677_, v_arg_672_);
v___x_684_ = lean_apply_4(v_toBind_678_, lean_box(0), lean_box(0), v___x_683_, v___f_682_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__8(lean_object* v_arg_685_, lean_object* v_arg_686_, lean_object* v_toPure_687_, lean_object* v_image_688_, lean_object* v_e_689_, lean_object* v_toBind_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_toVar_693_, lean_object* v_____x_694_){
_start:
{
lean_object* v_fst_695_; lean_object* v_snd_696_; lean_object* v___f_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v_fst_695_ = lean_ctor_get(v_____x_694_, 0);
lean_inc(v_fst_695_);
v_snd_696_ = lean_ctor_get(v_____x_694_, 1);
lean_inc(v_snd_696_);
lean_dec_ref(v_____x_694_);
lean_inc(v_toBind_690_);
lean_inc(v_image_688_);
lean_inc_ref(v_arg_686_);
v___f_697_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6), 9, 8);
lean_closure_set(v___f_697_, 0, v_arg_685_);
lean_closure_set(v___f_697_, 1, v_arg_686_);
lean_closure_set(v___f_697_, 2, v_fst_695_);
lean_closure_set(v___f_697_, 3, v_snd_696_);
lean_closure_set(v___f_697_, 4, v_toPure_687_);
lean_closure_set(v___f_697_, 5, v_image_688_);
lean_closure_set(v___f_697_, 6, v_e_689_);
lean_closure_set(v___f_697_, 7, v_toBind_690_);
v___x_698_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_691_, v_inst_692_, v_toVar_693_, v_image_688_, v_arg_686_);
v___x_699_ = lean_apply_4(v_toBind_690_, lean_box(0), lean_box(0), v___x_698_, v___f_697_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__9(lean_object* v_arg_700_, lean_object* v_arg_701_, lean_object* v_toPure_702_, lean_object* v_image_703_, lean_object* v_e_704_, lean_object* v_toBind_705_, lean_object* v_inst_706_, lean_object* v_inst_707_, lean_object* v_toVar_708_, lean_object* v_____x_709_){
_start:
{
lean_object* v_fst_710_; lean_object* v_snd_711_; lean_object* v___f_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v_fst_710_ = lean_ctor_get(v_____x_709_, 0);
lean_inc(v_fst_710_);
v_snd_711_ = lean_ctor_get(v_____x_709_, 1);
lean_inc(v_snd_711_);
lean_dec_ref(v_____x_709_);
lean_inc(v_toBind_705_);
lean_inc(v_image_703_);
lean_inc_ref(v_arg_701_);
v___f_712_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11), 9, 8);
lean_closure_set(v___f_712_, 0, v_arg_700_);
lean_closure_set(v___f_712_, 1, v_arg_701_);
lean_closure_set(v___f_712_, 2, v_fst_710_);
lean_closure_set(v___f_712_, 3, v_snd_711_);
lean_closure_set(v___f_712_, 4, v_toPure_702_);
lean_closure_set(v___f_712_, 5, v_image_703_);
lean_closure_set(v___f_712_, 6, v_e_704_);
lean_closure_set(v___f_712_, 7, v_toBind_705_);
v___x_713_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_706_, v_inst_707_, v_toVar_708_, v_image_703_, v_arg_701_);
v___x_714_ = lean_apply_4(v_toBind_705_, lean_box(0), lean_box(0), v___x_713_, v___f_712_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12(lean_object* v_toVar_715_, lean_object* v_e_716_, lean_object* v_toPure_717_, lean_object* v_inst_718_, lean_object* v_inst_719_, lean_object* v_image_720_, lean_object* v_toBind_721_, lean_object* v___f_722_, lean_object* v_____x_723_){
_start:
{
lean_object* v___x_724_; uint8_t v___x_725_; 
v___x_724_ = l_Lean_Expr_cleanupAnnotations(v_____x_723_);
v___x_725_ = l_Lean_Expr_isApp(v___x_724_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; 
lean_dec_ref(v___x_724_);
lean_dec(v___f_722_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_726_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_726_;
}
else
{
lean_object* v___x_727_; uint8_t v___x_728_; 
v___x_727_ = l_Lean_Expr_appFnCleanup___redArg(v___x_724_);
v___x_728_ = l_Lean_Expr_isApp(v___x_727_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; 
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec(v___f_722_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_729_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_729_;
}
else
{
lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_730_ = l_Lean_Expr_appFnCleanup___redArg(v___x_727_);
v___x_731_ = l_Lean_Expr_isApp(v___x_730_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; 
lean_dec_ref(v___x_730_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec(v___f_722_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_732_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_732_;
}
else
{
lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v___x_735_; 
v___x_733_ = l_Lean_Expr_appFnCleanup___redArg(v___x_730_);
v___x_734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_735_ = l_Lean_Expr_isConstOf(v___x_733_, v___x_734_);
if (v___x_735_ == 0)
{
uint8_t v___x_736_; 
lean_dec(v___f_722_);
v___x_736_ = l_Lean_Expr_isApp(v___x_733_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
lean_dec_ref(v___x_733_);
lean_dec_ref(v___x_730_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_737_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_737_;
}
else
{
lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_738_ = l_Lean_Expr_appFnCleanup___redArg(v___x_733_);
lean_dec_ref(v___x_733_);
v___x_739_ = l_Lean_Expr_isApp(v___x_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; 
lean_dec_ref(v___x_738_);
lean_dec_ref(v___x_730_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_740_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_740_;
}
else
{
lean_object* v___x_741_; uint8_t v___x_742_; 
v___x_741_ = l_Lean_Expr_appFnCleanup___redArg(v___x_738_);
lean_dec_ref(v___x_738_);
v___x_742_ = l_Lean_Expr_isApp(v___x_741_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; 
lean_dec_ref(v___x_741_);
lean_dec_ref(v___x_730_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_743_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_743_;
}
else
{
lean_object* v_arg_744_; lean_object* v_arg_745_; lean_object* v_arg_746_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v_arg_744_ = lean_ctor_get(v___x_724_, 1);
lean_inc_ref(v_arg_744_);
lean_dec_ref(v___x_724_);
v_arg_745_ = lean_ctor_get(v___x_727_, 1);
lean_inc_ref(v_arg_745_);
lean_dec_ref(v___x_727_);
v_arg_746_ = lean_ctor_get(v___x_730_, 1);
lean_inc_ref(v_arg_746_);
lean_dec_ref(v___x_730_);
v___x_747_ = l_Lean_Expr_appFnCleanup___redArg(v___x_741_);
lean_dec_ref(v___x_741_);
v___x_748_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_749_ = l_Lean_Expr_isConstOf(v___x_747_, v___x_748_);
if (v___x_749_ == 0)
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_751_ = l_Lean_Expr_isConstOf(v___x_747_, v___x_750_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_752_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_753_ = l_Lean_Expr_isConstOf(v___x_747_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; uint8_t v___x_755_; 
v___x_754_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_755_ = l_Lean_Expr_isConstOf(v___x_747_, v___x_754_);
if (v___x_755_ == 0)
{
lean_object* v___x_756_; uint8_t v___x_757_; 
v___x_756_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_757_ = l_Lean_Expr_isConstOf(v___x_747_, v___x_756_);
lean_dec_ref(v___x_747_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; 
lean_dec_ref(v_arg_746_);
lean_dec_ref(v_arg_745_);
lean_dec_ref(v_arg_744_);
lean_dec(v_toBind_721_);
lean_dec(v_image_720_);
lean_dec(v_inst_719_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
v___x_758_ = lean_apply_1(v_toVar_715_, v_e_716_);
return v___x_758_;
}
else
{
lean_object* v___f_759_; lean_object* v___f_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
lean_inc_n(v_toBind_721_, 2);
lean_inc(v_image_720_);
lean_inc(v_toVar_715_);
lean_inc_n(v_inst_719_, 2);
lean_inc_ref(v_inst_718_);
lean_inc_ref(v_arg_745_);
v___f_759_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__2), 9, 8);
lean_closure_set(v___f_759_, 0, v_arg_745_);
lean_closure_set(v___f_759_, 1, v_arg_744_);
lean_closure_set(v___f_759_, 2, v_toPure_717_);
lean_closure_set(v___f_759_, 3, v_inst_718_);
lean_closure_set(v___f_759_, 4, v_inst_719_);
lean_closure_set(v___f_759_, 5, v_toVar_715_);
lean_closure_set(v___f_759_, 6, v_image_720_);
lean_closure_set(v___f_759_, 7, v_toBind_721_);
v___f_760_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_760_, 0, v_toVar_715_);
lean_closure_set(v___f_760_, 1, v_e_716_);
lean_closure_set(v___f_760_, 2, v_inst_718_);
lean_closure_set(v___f_760_, 3, v_inst_719_);
lean_closure_set(v___f_760_, 4, v_image_720_);
lean_closure_set(v___f_760_, 5, v_arg_745_);
lean_closure_set(v___f_760_, 6, v_toBind_721_);
lean_closure_set(v___f_760_, 7, v___f_759_);
v___x_761_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHAddNat___boxed), 6, 1);
lean_closure_set(v___x_761_, 0, v_arg_746_);
v___x_762_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_761_);
v___x_763_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_762_, v___f_760_);
return v___x_763_;
}
}
else
{
lean_object* v___f_764_; lean_object* v___f_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
lean_dec_ref(v___x_747_);
lean_inc_n(v_toBind_721_, 2);
lean_inc(v_image_720_);
lean_inc(v_toVar_715_);
lean_inc_n(v_inst_719_, 2);
lean_inc_ref(v_inst_718_);
lean_inc_ref(v_arg_745_);
v___f_764_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__5), 9, 8);
lean_closure_set(v___f_764_, 0, v_arg_745_);
lean_closure_set(v___f_764_, 1, v_arg_744_);
lean_closure_set(v___f_764_, 2, v_toPure_717_);
lean_closure_set(v___f_764_, 3, v_inst_718_);
lean_closure_set(v___f_764_, 4, v_inst_719_);
lean_closure_set(v___f_764_, 5, v_toVar_715_);
lean_closure_set(v___f_764_, 6, v_image_720_);
lean_closure_set(v___f_764_, 7, v_toBind_721_);
v___f_765_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_765_, 0, v_toVar_715_);
lean_closure_set(v___f_765_, 1, v_e_716_);
lean_closure_set(v___f_765_, 2, v_inst_718_);
lean_closure_set(v___f_765_, 3, v_inst_719_);
lean_closure_set(v___f_765_, 4, v_image_720_);
lean_closure_set(v___f_765_, 5, v_arg_745_);
lean_closure_set(v___f_765_, 6, v_toBind_721_);
lean_closure_set(v___f_765_, 7, v___f_764_);
v___x_766_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHMulNat___boxed), 6, 1);
lean_closure_set(v___x_766_, 0, v_arg_746_);
v___x_767_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_766_);
v___x_768_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_767_, v___f_765_);
return v___x_768_;
}
}
else
{
lean_object* v___f_769_; lean_object* v___f_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
lean_dec_ref(v___x_747_);
lean_inc(v_toVar_715_);
lean_inc_n(v_inst_719_, 2);
lean_inc_ref(v_inst_718_);
lean_inc_n(v_toBind_721_, 2);
lean_inc_ref(v_e_716_);
lean_inc(v_image_720_);
lean_inc_ref(v_arg_745_);
v___f_769_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__8), 10, 9);
lean_closure_set(v___f_769_, 0, v_arg_745_);
lean_closure_set(v___f_769_, 1, v_arg_744_);
lean_closure_set(v___f_769_, 2, v_toPure_717_);
lean_closure_set(v___f_769_, 3, v_image_720_);
lean_closure_set(v___f_769_, 4, v_e_716_);
lean_closure_set(v___f_769_, 5, v_toBind_721_);
lean_closure_set(v___f_769_, 6, v_inst_718_);
lean_closure_set(v___f_769_, 7, v_inst_719_);
lean_closure_set(v___f_769_, 8, v_toVar_715_);
v___f_770_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_770_, 0, v_toVar_715_);
lean_closure_set(v___f_770_, 1, v_e_716_);
lean_closure_set(v___f_770_, 2, v_inst_718_);
lean_closure_set(v___f_770_, 3, v_inst_719_);
lean_closure_set(v___f_770_, 4, v_image_720_);
lean_closure_set(v___f_770_, 5, v_arg_745_);
lean_closure_set(v___f_770_, 6, v_toBind_721_);
lean_closure_set(v___f_770_, 7, v___f_769_);
v___x_771_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHDivNat___boxed), 6, 1);
lean_closure_set(v___x_771_, 0, v_arg_746_);
v___x_772_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_771_);
v___x_773_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_772_, v___f_770_);
return v___x_773_;
}
}
else
{
lean_object* v___f_774_; lean_object* v___f_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec_ref(v___x_747_);
lean_inc(v_toVar_715_);
lean_inc_n(v_inst_719_, 2);
lean_inc_ref(v_inst_718_);
lean_inc_n(v_toBind_721_, 2);
lean_inc_ref(v_e_716_);
lean_inc(v_image_720_);
lean_inc_ref(v_arg_745_);
v___f_774_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__9), 10, 9);
lean_closure_set(v___f_774_, 0, v_arg_745_);
lean_closure_set(v___f_774_, 1, v_arg_744_);
lean_closure_set(v___f_774_, 2, v_toPure_717_);
lean_closure_set(v___f_774_, 3, v_image_720_);
lean_closure_set(v___f_774_, 4, v_e_716_);
lean_closure_set(v___f_774_, 5, v_toBind_721_);
lean_closure_set(v___f_774_, 6, v_inst_718_);
lean_closure_set(v___f_774_, 7, v_inst_719_);
lean_closure_set(v___f_774_, 8, v_toVar_715_);
v___f_775_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_775_, 0, v_toVar_715_);
lean_closure_set(v___f_775_, 1, v_e_716_);
lean_closure_set(v___f_775_, 2, v_inst_718_);
lean_closure_set(v___f_775_, 3, v_inst_719_);
lean_closure_set(v___f_775_, 4, v_image_720_);
lean_closure_set(v___f_775_, 5, v_arg_745_);
lean_closure_set(v___f_775_, 6, v_toBind_721_);
lean_closure_set(v___f_775_, 7, v___f_774_);
v___x_776_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHModNat___boxed), 6, 1);
lean_closure_set(v___x_776_, 0, v_arg_746_);
v___x_777_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_776_);
v___x_778_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_777_, v___f_775_);
return v___x_778_;
}
}
else
{
lean_object* v___f_779_; lean_object* v___f_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
lean_dec_ref(v___x_747_);
lean_inc_n(v_toBind_721_, 2);
lean_inc_ref(v_e_716_);
lean_inc(v_image_720_);
lean_inc_ref(v_arg_745_);
v___f_779_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13), 7, 6);
lean_closure_set(v___f_779_, 0, v_arg_745_);
lean_closure_set(v___f_779_, 1, v_arg_744_);
lean_closure_set(v___f_779_, 2, v_toPure_717_);
lean_closure_set(v___f_779_, 3, v_image_720_);
lean_closure_set(v___f_779_, 4, v_e_716_);
lean_closure_set(v___f_779_, 5, v_toBind_721_);
lean_inc(v_inst_719_);
v___f_780_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_780_, 0, v_toVar_715_);
lean_closure_set(v___f_780_, 1, v_e_716_);
lean_closure_set(v___f_780_, 2, v_inst_718_);
lean_closure_set(v___f_780_, 3, v_inst_719_);
lean_closure_set(v___f_780_, 4, v_image_720_);
lean_closure_set(v___f_780_, 5, v_arg_745_);
lean_closure_set(v___f_780_, 6, v_toBind_721_);
lean_closure_set(v___f_780_, 7, v___f_779_);
v___x_781_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstHPowNat___boxed), 6, 1);
lean_closure_set(v___x_781_, 0, v_arg_746_);
v___x_782_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_781_);
v___x_783_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_782_, v___f_780_);
return v___x_783_;
}
}
}
}
}
else
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
lean_dec_ref(v___x_733_);
lean_dec_ref(v___x_730_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec(v_image_720_);
lean_dec_ref(v_inst_718_);
lean_dec(v_toPure_717_);
lean_dec(v_toVar_715_);
v___x_784_ = lean_alloc_closure((void*)(l_Lean_Meta_getNatValue_x3f___boxed), 6, 1);
lean_closure_set(v___x_784_, 0, v_e_716_);
v___x_785_ = lean_apply_2(v_inst_719_, lean_box(0), v___x_784_);
v___x_786_ = lean_apply_4(v_toBind_721_, lean_box(0), lean_box(0), v___x_785_, v___f_722_);
return v___x_786_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___boxed(lean_object* v_toVar_787_, lean_object* v_e_788_, lean_object* v_toPure_789_, lean_object* v_inst_790_, lean_object* v_inst_791_, lean_object* v_image_792_, lean_object* v_toBind_793_, lean_object* v___f_794_, lean_object* v_____x_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12(v_toVar_787_, v_e_788_, v_toPure_789_, v_inst_790_, v_inst_791_, v_image_792_, v_toBind_793_, v___f_794_, v_____x_795_);
lean_dec_ref(v_____x_795_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(lean_object* v_inst_797_, lean_object* v_inst_798_, lean_object* v_toVar_799_, lean_object* v_image_800_, lean_object* v_e_801_){
_start:
{
lean_object* v_toApplicative_802_; lean_object* v_toBind_803_; lean_object* v_toPure_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___f_807_; lean_object* v___f_808_; lean_object* v___x_809_; 
v_toApplicative_802_ = lean_ctor_get(v_inst_797_, 0);
v_toBind_803_ = lean_ctor_get(v_inst_797_, 1);
lean_inc_n(v_toBind_803_, 2);
v_toPure_804_ = lean_ctor_get(v_toApplicative_802_, 1);
lean_inc_n(v_toPure_804_, 2);
lean_inc_ref_n(v_e_801_, 2);
v___x_805_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_805_, 0, v_e_801_);
lean_inc(v_inst_798_);
v___x_806_ = lean_apply_2(v_inst_798_, lean_box(0), v___x_805_);
lean_inc(v_toVar_799_);
v___f_807_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0), 4, 3);
lean_closure_set(v___f_807_, 0, v_e_801_);
lean_closure_set(v___f_807_, 1, v_toPure_804_);
lean_closure_set(v___f_807_, 2, v_toVar_799_);
v___f_808_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___boxed), 9, 8);
lean_closure_set(v___f_808_, 0, v_toVar_799_);
lean_closure_set(v___f_808_, 1, v_e_801_);
lean_closure_set(v___f_808_, 2, v_toPure_804_);
lean_closure_set(v___f_808_, 3, v_inst_797_);
lean_closure_set(v___f_808_, 4, v_inst_798_);
lean_closure_set(v___f_808_, 5, v_image_800_);
lean_closure_set(v___f_808_, 6, v_toBind_803_);
lean_closure_set(v___f_808_, 7, v___f_807_);
v___x_809_ = lean_apply_4(v_toBind_803_, lean_box(0), lean_box(0), v___x_806_, v___f_808_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__2(lean_object* v_arg_810_, lean_object* v_arg_811_, lean_object* v_toPure_812_, lean_object* v_inst_813_, lean_object* v_inst_814_, lean_object* v_toVar_815_, lean_object* v_image_816_, lean_object* v_toBind_817_, lean_object* v_____x_818_){
_start:
{
lean_object* v_fst_819_; lean_object* v_snd_820_; lean_object* v___f_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v_fst_819_ = lean_ctor_get(v_____x_818_, 0);
lean_inc(v_fst_819_);
v_snd_820_ = lean_ctor_get(v_____x_818_, 1);
lean_inc(v_snd_820_);
lean_dec_ref(v_____x_818_);
lean_inc_ref(v_arg_811_);
v___f_821_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1), 6, 5);
lean_closure_set(v___f_821_, 0, v_arg_810_);
lean_closure_set(v___f_821_, 1, v_arg_811_);
lean_closure_set(v___f_821_, 2, v_fst_819_);
lean_closure_set(v___f_821_, 3, v_snd_820_);
lean_closure_set(v___f_821_, 4, v_toPure_812_);
v___x_822_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_813_, v_inst_814_, v_toVar_815_, v_image_816_, v_arg_811_);
v___x_823_ = lean_apply_4(v_toBind_817_, lean_box(0), lean_box(0), v___x_822_, v___f_821_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux(lean_object* v_m_824_, lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_toVar_827_, lean_object* v_image_828_, lean_object* v_e_829_){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg(v_inst_825_, v_inst_826_, v_toVar_827_, v_image_828_, v_e_829_);
return v___x_830_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_831_, lean_object* v_k_832_, uint8_t v_miss_833_, size_t v_i_834_){
_start:
{
size_t v___x_835_; uint8_t v___x_836_; 
v___x_835_ = lean_array_size(v_keys_831_);
v___x_836_ = lean_usize_dec_lt(v_i_834_, v___x_835_);
if (v___x_836_ == 0)
{
return v_miss_833_;
}
else
{
lean_object* v_key_837_; size_t v___x_838_; size_t v___x_839_; uint8_t v___x_840_; 
v_key_837_ = lean_array_uget_borrowed(v_keys_831_, v_i_834_);
v___x_838_ = lean_ptr_addr(v_k_832_);
v___x_839_ = lean_ptr_addr(v_key_837_);
v___x_840_ = lean_usize_dec_eq(v___x_838_, v___x_839_);
if (v___x_840_ == 0)
{
size_t v___x_841_; size_t v___x_842_; 
v___x_841_ = ((size_t)1ULL);
v___x_842_ = lean_usize_add(v_i_834_, v___x_841_);
v_i_834_ = v___x_842_;
goto _start;
}
else
{
return v___x_840_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_844_, lean_object* v_k_845_, lean_object* v_miss_846_, lean_object* v_i_847_){
_start:
{
uint8_t v_miss_boxed_848_; size_t v_i_boxed_849_; uint8_t v_res_850_; lean_object* v_r_851_; 
v_miss_boxed_848_ = lean_unbox(v_miss_846_);
v_i_boxed_849_ = lean_unbox_usize(v_i_847_);
lean_dec(v_i_847_);
v_res_850_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(v_keys_844_, v_k_845_, v_miss_boxed_848_, v_i_boxed_849_);
lean_dec_ref(v_k_845_);
lean_dec_ref(v_keys_844_);
v_r_851_ = lean_box(v_res_850_);
return v_r_851_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(lean_object* v_x_852_, size_t v_x_853_, lean_object* v_x_854_){
_start:
{
if (lean_ptr_tag(v_x_852_) == 0)
{
lean_object* v_es_855_; lean_object* v___x_856_; size_t v___x_857_; size_t v___x_858_; lean_object* v_j_859_; lean_object* v___x_860_; 
v_es_855_ = lean_ctor_get(v_x_852_, 0);
v___x_856_ = lean_box(2);
v___x_857_ = ((size_t)31ULL);
v___x_858_ = lean_usize_land(v_x_853_, v___x_857_);
v_j_859_ = lean_usize_to_nat(v___x_858_);
v___x_860_ = lean_array_get_borrowed(v___x_856_, v_es_855_, v_j_859_);
lean_dec(v_j_859_);
switch(lean_obj_tag(v___x_860_))
{
case 0:
{
lean_object* v_key_861_; size_t v___x_862_; size_t v___x_863_; uint8_t v___x_864_; 
v_key_861_ = lean_ctor_get(v___x_860_, 0);
v___x_862_ = lean_ptr_addr(v_x_854_);
v___x_863_ = lean_ptr_addr(v_key_861_);
v___x_864_ = lean_usize_dec_eq(v___x_862_, v___x_863_);
return v___x_864_;
}
case 1:
{
lean_object* v_node_865_; size_t v___x_866_; size_t v___x_867_; 
v_node_865_ = lean_ctor_get(v___x_860_, 0);
v___x_866_ = ((size_t)5ULL);
v___x_867_ = lean_usize_shift_right(v_x_853_, v___x_866_);
v_x_852_ = v_node_865_;
v_x_853_ = v___x_867_;
goto _start;
}
case 2:
{
uint8_t v___x_869_; 
v___x_869_ = 0;
return v___x_869_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_870_; uint8_t v___x_871_; size_t v_i_872_; uint8_t v___x_873_; 
v_ks_870_ = lean_ctor_get(v_x_852_, 0);
v___x_871_ = 0;
v_i_872_ = ((size_t)0ULL);
v___x_873_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(v_ks_870_, v_x_854_, v___x_871_, v_i_872_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg___boxed(lean_object* v_x_874_, lean_object* v_x_875_, lean_object* v_x_876_){
_start:
{
size_t v_x_26705__boxed_877_; uint8_t v_res_878_; lean_object* v_r_879_; 
v_x_26705__boxed_877_ = lean_unbox_usize(v_x_875_);
lean_dec(v_x_875_);
v_res_878_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(v_x_874_, v_x_26705__boxed_877_, v_x_876_);
lean_dec_ref(v_x_876_);
lean_dec_ref(v_x_874_);
v_r_879_ = lean_box(v_res_878_);
return v_r_879_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(lean_object* v_x_880_, lean_object* v_x_881_){
_start:
{
size_t v___x_882_; size_t v___x_883_; size_t v___x_884_; uint64_t v___x_885_; size_t v___x_886_; uint8_t v___x_887_; 
v___x_882_ = lean_ptr_addr(v_x_881_);
v___x_883_ = ((size_t)3ULL);
v___x_884_ = lean_usize_shift_right(v___x_882_, v___x_883_);
v___x_885_ = lean_usize_to_uint64(v___x_884_);
v___x_886_ = lean_uint64_to_usize(v___x_885_);
v___x_887_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(v_x_880_, v___x_886_, v_x_881_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg___boxed(lean_object* v_x_888_, lean_object* v_x_889_){
_start:
{
uint8_t v_res_890_; lean_object* v_r_891_; 
v_res_890_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_x_888_, v_x_889_);
lean_dec_ref(v_x_889_);
lean_dec_ref(v_x_888_);
v_r_891_ = lean_box(v_res_890_);
return v_r_891_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_901_ = lean_box(0);
v___x_902_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__4));
v___x_903_ = l_Lean_mkConst(v___x_902_, v___x_901_);
return v___x_903_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(lean_object* v_e_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
lean_object* v___y_917_; lean_object* v_t_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; lean_object* v_e_959_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_974_; uint8_t v___y_975_; 
lean_inc_ref(v_e_904_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_904_, v___y_912_);
v___y_974_ = _res.v0;
v___y_975_ = _res.v1;
}
if (v___y_975_ == 0)
{
lean_object* v___x_976_; uint8_t v___x_977_; 
v___x_976_ = l_Lean_Expr_cleanupAnnotations(v___y_974_);
lean_dec(v___y_974_);
v___x_977_ = l_Lean_Expr_isApp(v___x_976_);
if (v___x_977_ == 0)
{
lean_dec_ref(v___x_976_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_978_ = l_Lean_Expr_appFnCleanup___redArg(v___x_976_);
v___x_979_ = l_Lean_Expr_isApp(v___x_978_);
if (v___x_979_ == 0)
{
lean_dec_ref(v___x_978_);
lean_dec_ref(v___x_976_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___x_980_; uint8_t v___x_981_; 
v___x_980_ = l_Lean_Expr_appFnCleanup___redArg(v___x_978_);
v___x_981_ = l_Lean_Expr_isApp(v___x_980_);
if (v___x_981_ == 0)
{
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_978_);
lean_dec_ref(v___x_976_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_982_ = l_Lean_Expr_appFnCleanup___redArg(v___x_980_);
v___x_983_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_984_ = l_Lean_Expr_isConstOf(v___x_982_, v___x_983_);
if (v___x_984_ == 0)
{
uint8_t v___x_985_; 
v___x_985_ = l_Lean_Expr_isApp(v___x_982_);
if (v___x_985_ == 0)
{
lean_dec_ref(v___x_982_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_978_);
lean_dec_ref(v___x_976_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_986_ = l_Lean_Expr_appFnCleanup___redArg(v___x_982_);
lean_dec_ref(v___x_982_);
v___x_987_ = l_Lean_Expr_isApp(v___x_986_);
if (v___x_987_ == 0)
{
lean_dec_ref(v___x_986_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_978_);
lean_dec_ref(v___x_976_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___x_988_; uint8_t v___x_989_; 
v___x_988_ = l_Lean_Expr_appFnCleanup___redArg(v___x_986_);
lean_dec_ref(v___x_986_);
v___x_989_ = l_Lean_Expr_isApp(v___x_988_);
if (v___x_989_ == 0)
{
lean_dec_ref(v___x_988_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_978_);
lean_dec_ref(v___x_976_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v_arg_990_; lean_object* v_arg_991_; lean_object* v_arg_992_; lean_object* v___x_993_; lean_object* v___x_994_; uint8_t v___x_995_; 
v_arg_990_ = lean_ctor_get(v___x_976_, 1);
lean_inc_ref(v_arg_990_);
lean_dec_ref(v___x_976_);
v_arg_991_ = lean_ctor_get(v___x_978_, 1);
lean_inc_ref(v_arg_991_);
lean_dec_ref(v___x_978_);
v_arg_992_ = lean_ctor_get(v___x_980_, 1);
lean_inc_ref(v_arg_992_);
lean_dec_ref(v___x_980_);
v___x_993_ = l_Lean_Expr_appFnCleanup___redArg(v___x_988_);
lean_dec_ref(v___x_988_);
v___x_994_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_995_ = l_Lean_Expr_isConstOf(v___x_993_, v___x_994_);
if (v___x_995_ == 0)
{
lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_996_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_997_ = l_Lean_Expr_isConstOf(v___x_993_, v___x_996_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_998_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_999_ = l_Lean_Expr_isConstOf(v___x_993_, v___x_998_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1001_ = l_Lean_Expr_isConstOf(v___x_993_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1003_ = l_Lean_Expr_isConstOf(v___x_993_, v___x_1002_);
lean_dec_ref(v___x_993_);
if (v___x_1003_ == 0)
{
lean_dec_ref(v_arg_992_);
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___y_1004_; uint8_t v___y_1005_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_992_, v___y_912_);
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
if (v___y_1005_ == 0)
{
uint8_t v___x_1006_; 
v___x_1006_ = lean_unbox(v___y_1004_);
lean_dec(v___y_1004_);
if (v___x_1006_ == 0)
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___y_1007_; uint8_t v___y_1008_; 
lean_dec_ref(v_e_904_);
lean_inc_ref(v_arg_991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_991_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1007_ = _res.v0;
v___y_1008_ = _res.v1;
}
if (v___y_1008_ == 0)
{
lean_object* v_fst_1009_; lean_object* v_snd_1010_; lean_object* v___y_1011_; uint8_t v___y_1012_; 
v_fst_1009_ = lean_ctor_get(v___y_1007_, 0);
lean_inc(v_fst_1009_);
v_snd_1010_ = lean_ctor_get(v___y_1007_, 1);
lean_inc(v_snd_1010_);
lean_dec(v___y_1007_);
lean_inc_ref(v_arg_990_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_990_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1012_ == 0)
{
lean_object* v_fst_1013_; lean_object* v_snd_1014_; lean_object* v___x_1016_; uint8_t v_isShared_1017_; uint8_t v_isSharedCheck_1025_; 
v_fst_1013_ = lean_ctor_get(v___y_1011_, 0);
v_snd_1014_ = lean_ctor_get(v___y_1011_, 1);
v_isSharedCheck_1025_ = !lean_is_exclusive(v___y_1011_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1016_ = v___y_1011_;
v_isShared_1017_ = v_isSharedCheck_1025_;
goto v_resetjp_1015_;
}
else
{
lean_inc(v_snd_1014_);
lean_inc(v_fst_1013_);
lean_dec(v___y_1011_);
v___x_1016_ = lean_box(0);
v_isShared_1017_ = v_isSharedCheck_1025_;
goto v_resetjp_1015_;
}
v_resetjp_1015_:
{
lean_object* v___x_1018_; lean_object* v_h_1019_; lean_object* v___x_1020_; lean_object* v___x_1022_; 
v___x_1018_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2);
lean_inc(v_fst_1013_);
lean_inc(v_fst_1009_);
v_h_1019_ = l_Lean_mkApp6(v___x_1018_, v_arg_991_, v_arg_990_, v_fst_1009_, v_fst_1013_, v_snd_1010_, v_snd_1014_);
v___x_1020_ = l_Lean_mkIntAdd(v_fst_1009_, v_fst_1013_);
if (v_isShared_1017_ == 0)
{
lean_ctor_set(v___x_1016_, 1, v_h_1019_);
lean_ctor_set(v___x_1016_, 0, v___x_1020_);
v___x_1022_ = v___x_1016_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1020_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_h_1019_);
v___x_1022_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
uint8_t v_tag_1023_; 
v_tag_1023_ = 0;
struct lean_results_1 _res = {v___x_1022_, v_tag_1023_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1010_);
lean_dec(v_fst_1009_);
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
struct lean_results_1 _res = {v___y_1011_, v___y_1012_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
struct lean_results_1 _res = {v___y_1007_, v___y_1008_};
return _res;
}
}
}
else
{
uint8_t v_tag_1026_; 
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1026_};
return _res;
}
}
}
else
{
lean_object* v___y_1027_; uint8_t v___y_1028_; 
lean_dec_ref(v___x_993_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_arg_992_, v___y_912_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
if (v___y_1028_ == 0)
{
uint8_t v___x_1029_; 
v___x_1029_ = lean_unbox(v___y_1027_);
lean_dec(v___y_1027_);
if (v___x_1029_ == 0)
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___y_1030_; uint8_t v___y_1031_; 
lean_dec_ref(v_e_904_);
lean_inc_ref(v_arg_991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_991_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
if (v___y_1031_ == 0)
{
lean_object* v_fst_1032_; lean_object* v_snd_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; 
v_fst_1032_ = lean_ctor_get(v___y_1030_, 0);
lean_inc(v_fst_1032_);
v_snd_1033_ = lean_ctor_get(v___y_1030_, 1);
lean_inc(v_snd_1033_);
lean_dec(v___y_1030_);
lean_inc_ref(v_arg_990_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_990_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
if (v___y_1035_ == 0)
{
lean_object* v_fst_1036_; lean_object* v_snd_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1048_; 
v_fst_1036_ = lean_ctor_get(v___y_1034_, 0);
v_snd_1037_ = lean_ctor_get(v___y_1034_, 1);
v_isSharedCheck_1048_ = !lean_is_exclusive(v___y_1034_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1039_ = v___y_1034_;
v_isShared_1040_ = v_isSharedCheck_1048_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_snd_1037_);
lean_inc(v_fst_1036_);
lean_dec(v___y_1034_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1048_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1041_; lean_object* v_h_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
v___x_1041_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2);
lean_inc(v_fst_1036_);
lean_inc(v_fst_1032_);
v_h_1042_ = l_Lean_mkApp6(v___x_1041_, v_arg_991_, v_arg_990_, v_fst_1032_, v_fst_1036_, v_snd_1033_, v_snd_1037_);
v___x_1043_ = l_Lean_mkIntMul(v_fst_1032_, v_fst_1036_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 1, v_h_1042_);
lean_ctor_set(v___x_1039_, 0, v___x_1043_);
v___x_1045_ = v___x_1039_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v___x_1043_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_h_1042_);
v___x_1045_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
uint8_t v_tag_1046_; 
v_tag_1046_ = 0;
struct lean_results_1 _res = {v___x_1045_, v_tag_1046_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1033_);
lean_dec(v_fst_1032_);
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
struct lean_results_1 _res = {v___y_1034_, v___y_1035_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
struct lean_results_1 _res = {v___y_1030_, v___y_1031_};
return _res;
}
}
}
else
{
uint8_t v_tag_1049_; 
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1049_};
return _res;
}
}
}
else
{
lean_object* v___y_1050_; uint8_t v___y_1051_; 
lean_dec_ref(v___x_993_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_arg_992_, v___y_912_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
if (v___y_1051_ == 0)
{
uint8_t v___x_1052_; 
v___x_1052_ = lean_unbox(v___y_1050_);
lean_dec(v___y_1050_);
if (v___x_1052_ == 0)
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___y_1053_; uint8_t v___y_1054_; 
lean_inc_ref(v_arg_991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_991_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_object* v_fst_1055_; lean_object* v_snd_1056_; lean_object* v___y_1057_; uint8_t v___y_1058_; 
v_fst_1055_ = lean_ctor_get(v___y_1053_, 0);
lean_inc(v_fst_1055_);
v_snd_1056_ = lean_ctor_get(v___y_1053_, 1);
lean_inc(v_snd_1056_);
lean_dec(v___y_1053_);
lean_inc_ref(v_arg_990_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_990_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1057_ = _res.v0;
v___y_1058_ = _res.v1;
}
if (v___y_1058_ == 0)
{
lean_object* v_fst_1059_; lean_object* v_snd_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1074_; 
v_fst_1059_ = lean_ctor_get(v___y_1057_, 0);
v_snd_1060_ = lean_ctor_get(v___y_1057_, 1);
v_isSharedCheck_1074_ = !lean_is_exclusive(v___y_1057_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1062_ = v___y_1057_;
v_isShared_1063_ = v_isSharedCheck_1074_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_snd_1060_);
lean_inc(v_fst_1059_);
lean_dec(v___y_1057_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1074_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v___x_1064_; lean_object* v_h_1065_; lean_object* v___x_1066_; lean_object* v___y_1067_; uint8_t v___y_1068_; 
v___x_1064_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2);
lean_inc(v_fst_1059_);
lean_inc(v_fst_1055_);
v_h_1065_ = l_Lean_mkApp6(v___x_1064_, v_arg_991_, v_arg_990_, v_fst_1055_, v_fst_1059_, v_snd_1056_, v_snd_1060_);
v___x_1066_ = l_Lean_mkIntDiv(v_fst_1055_, v_fst_1059_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_904_, v___x_1066_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1067_ = _res.v0;
v___y_1068_ = _res.v1;
}
lean_dec_ref(v_e_904_);
if (v___y_1068_ == 0)
{
lean_object* v___x_1070_; 
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 1, v_h_1065_);
lean_ctor_set(v___x_1062_, 0, v___y_1067_);
v___x_1070_ = v___x_1062_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v___y_1067_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v_h_1065_);
v___x_1070_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
uint8_t v_tag_1071_; 
v_tag_1071_ = 0;
struct lean_results_1 _res = {v___x_1070_, v_tag_1071_};
return _res;
}
}
else
{
uint8_t v_tag_1073_; 
lean_dec_ref(v_h_1065_);
lean_del_object(v___x_1062_);
v_tag_1073_ = 1;
struct lean_results_1 _res = {v___y_1067_, v_tag_1073_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1056_);
lean_dec(v_fst_1055_);
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
struct lean_results_1 _res = {v___y_1057_, v___y_1058_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
struct lean_results_1 _res = {v___y_1053_, v___y_1054_};
return _res;
}
}
}
else
{
uint8_t v_tag_1075_; 
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
v_tag_1075_ = 1;
struct lean_results_1 _res = {v___y_1050_, v_tag_1075_};
return _res;
}
}
}
else
{
lean_object* v___y_1076_; uint8_t v___y_1077_; 
lean_dec_ref(v___x_993_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModNat___redArg(v_arg_992_, v___y_912_);
v___y_1076_ = _res.v0;
v___y_1077_ = _res.v1;
}
if (v___y_1077_ == 0)
{
uint8_t v___x_1078_; 
v___x_1078_ = lean_unbox(v___y_1076_);
lean_dec(v___y_1076_);
if (v___x_1078_ == 0)
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___y_1079_; uint8_t v___y_1080_; 
lean_inc_ref(v_arg_991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_991_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
lean_object* v_fst_1081_; lean_object* v_snd_1082_; lean_object* v___y_1083_; uint8_t v___y_1084_; 
v_fst_1081_ = lean_ctor_get(v___y_1079_, 0);
lean_inc(v_fst_1081_);
v_snd_1082_ = lean_ctor_get(v___y_1079_, 1);
lean_inc(v_snd_1082_);
lean_dec(v___y_1079_);
lean_inc_ref(v_arg_990_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_990_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
if (v___y_1084_ == 0)
{
lean_object* v_fst_1085_; lean_object* v_snd_1086_; lean_object* v___x_1088_; uint8_t v_isShared_1089_; uint8_t v_isSharedCheck_1100_; 
v_fst_1085_ = lean_ctor_get(v___y_1083_, 0);
v_snd_1086_ = lean_ctor_get(v___y_1083_, 1);
v_isSharedCheck_1100_ = !lean_is_exclusive(v___y_1083_);
if (v_isSharedCheck_1100_ == 0)
{
v___x_1088_ = v___y_1083_;
v_isShared_1089_ = v_isSharedCheck_1100_;
goto v_resetjp_1087_;
}
else
{
lean_inc(v_snd_1086_);
lean_inc(v_fst_1085_);
lean_dec(v___y_1083_);
v___x_1088_ = lean_box(0);
v_isShared_1089_ = v_isSharedCheck_1100_;
goto v_resetjp_1087_;
}
v_resetjp_1087_:
{
lean_object* v___x_1090_; lean_object* v_h_1091_; lean_object* v___x_1092_; lean_object* v___y_1093_; uint8_t v___y_1094_; 
v___x_1090_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2);
lean_inc(v_fst_1085_);
lean_inc(v_fst_1081_);
v_h_1091_ = l_Lean_mkApp6(v___x_1090_, v_arg_991_, v_arg_990_, v_fst_1081_, v_fst_1085_, v_snd_1082_, v_snd_1086_);
v___x_1092_ = l_Lean_mkIntMod(v_fst_1081_, v_fst_1085_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_904_, v___x_1092_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1093_ = _res.v0;
v___y_1094_ = _res.v1;
}
lean_dec_ref(v_e_904_);
if (v___y_1094_ == 0)
{
lean_object* v___x_1096_; 
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 1, v_h_1091_);
lean_ctor_set(v___x_1088_, 0, v___y_1093_);
v___x_1096_ = v___x_1088_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___y_1093_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_h_1091_);
v___x_1096_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
uint8_t v_tag_1097_; 
v_tag_1097_ = 0;
struct lean_results_1 _res = {v___x_1096_, v_tag_1097_};
return _res;
}
}
else
{
uint8_t v_tag_1099_; 
lean_dec_ref(v_h_1091_);
lean_del_object(v___x_1088_);
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1093_, v_tag_1099_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1082_);
lean_dec(v_fst_1081_);
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
struct lean_results_1 _res = {v___y_1083_, v___y_1084_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
struct lean_results_1 _res = {v___y_1079_, v___y_1080_};
return _res;
}
}
}
else
{
uint8_t v_tag_1101_; 
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1076_, v_tag_1101_};
return _res;
}
}
}
else
{
lean_object* v___y_1102_; uint8_t v___y_1103_; 
lean_dec_ref(v___x_993_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_arg_992_, v___y_912_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
if (v___y_1103_ == 0)
{
uint8_t v___x_1104_; 
v___x_1104_ = lean_unbox(v___y_1102_);
lean_dec(v___y_1102_);
if (v___x_1104_ == 0)
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
else
{
lean_object* v___y_1105_; uint8_t v___y_1106_; 
lean_inc_ref(v_arg_991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_arg_991_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_object* v_fst_1107_; lean_object* v_snd_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1122_; 
v_fst_1107_ = lean_ctor_get(v___y_1105_, 0);
v_snd_1108_ = lean_ctor_get(v___y_1105_, 1);
v_isSharedCheck_1122_ = !lean_is_exclusive(v___y_1105_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1110_ = v___y_1105_;
v_isShared_1111_ = v_isSharedCheck_1122_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_snd_1108_);
lean_inc(v_fst_1107_);
lean_dec(v___y_1105_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1122_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___x_1112_; lean_object* v_h_1113_; lean_object* v___x_1114_; lean_object* v___y_1115_; uint8_t v___y_1116_; 
v___x_1112_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2);
lean_inc(v_fst_1107_);
lean_inc_ref(v_arg_990_);
v_h_1113_ = l_Lean_mkApp4(v___x_1112_, v_arg_991_, v_arg_990_, v_fst_1107_, v_snd_1108_);
v___x_1114_ = l_Lean_mkIntPowNat(v_fst_1107_, v_arg_990_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natImage(v_e_904_, v___x_1114_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1115_ = _res.v0;
v___y_1116_ = _res.v1;
}
lean_dec_ref(v_e_904_);
if (v___y_1116_ == 0)
{
lean_object* v___x_1118_; 
if (v_isShared_1111_ == 0)
{
lean_ctor_set(v___x_1110_, 1, v_h_1113_);
lean_ctor_set(v___x_1110_, 0, v___y_1115_);
v___x_1118_ = v___x_1110_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___y_1115_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_h_1113_);
v___x_1118_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
uint8_t v_tag_1119_; 
v_tag_1119_ = 0;
struct lean_results_1 _res = {v___x_1118_, v_tag_1119_};
return _res;
}
}
else
{
uint8_t v_tag_1121_; 
lean_dec_ref(v_h_1113_);
lean_del_object(v___x_1110_);
v_tag_1121_ = 1;
struct lean_results_1 _res = {v___y_1115_, v_tag_1121_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
struct lean_results_1 _res = {v___y_1105_, v___y_1106_};
return _res;
}
}
}
else
{
uint8_t v_tag_1123_; 
lean_dec_ref(v_arg_991_);
lean_dec_ref(v_arg_990_);
lean_dec_ref(v_e_904_);
v_tag_1123_ = 1;
struct lean_results_1 _res = {v___y_1102_, v_tag_1123_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_1124_; uint8_t v___y_1125_; 
lean_dec_ref(v___x_982_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_978_);
lean_dec_ref(v___x_976_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_e_904_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
if (lean_obj_tag(v___y_1124_) == 1)
{
lean_object* v_val_1126_; lean_object* v___x_1127_; lean_object* v_h_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v_tag_1132_; 
v_val_1126_ = lean_ctor_get(v___y_1124_, 0);
lean_inc(v_val_1126_);
lean_dec_ref_known(v___y_1124_, 1);
v___x_1127_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4);
v_h_1128_ = l_Lean_Expr_app___override(v___x_1127_, v_e_904_);
v___x_1129_ = lean_nat_to_int(v_val_1126_);
v___x_1130_ = l_Lean_mkIntLit(v___x_1129_);
lean_dec(v___x_1129_);
v___x_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v_h_1128_);
v_tag_1132_ = 0;
struct lean_results_1 _res = {v___x_1131_, v_tag_1132_};
return _res;
}
else
{
lean_dec(v___y_1124_);
v_e_959_ = v_e_904_;
v___y_960_ = v___y_905_;
v___y_961_ = v___y_906_;
v___y_962_ = v___y_907_;
v___y_963_ = v___y_908_;
v___y_964_ = v___y_909_;
v___y_965_ = v___y_910_;
v___y_966_ = v___y_911_;
v___y_967_ = v___y_912_;
v___y_968_ = v___y_913_;
v___y_969_ = v___y_914_;
goto v___jp_958_;
}
}
else
{
uint8_t v_tag_1133_; 
lean_dec_ref(v_e_904_);
v_tag_1133_ = 1;
struct lean_results_1 _res = {v___y_1124_, v_tag_1133_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1134_; 
lean_dec_ref(v_e_904_);
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_974_, v_tag_1134_};
return _res;
}
v___jp_916_:
{
lean_object* v___x_929_; uint8_t v___x_930_; 
v___x_929_ = l_Lean_Expr_cleanupAnnotations(v_t_918_);
lean_dec_ref(v_t_918_);
v___x_930_ = l_Lean_Expr_isApp(v___x_929_);
if (v___x_930_ == 0)
{
lean_dec_ref(v___x_929_);
return l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_917_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
}
else
{
lean_object* v___x_933_; uint8_t v___x_934_; 
v___x_933_ = l_Lean_Expr_appFnCleanup___redArg(v___x_929_);
v___x_934_ = l_Lean_Expr_isApp(v___x_933_);
if (v___x_934_ == 0)
{
lean_dec_ref(v___x_933_);
lean_dec_ref(v___x_929_);
return l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_917_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
}
else
{
lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___x_937_ = l_Lean_Expr_appFnCleanup___redArg(v___x_933_);
v___x_938_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__2));
v___x_939_ = l_Lean_Expr_isConstOf(v___x_937_, v___x_938_);
lean_dec_ref(v___x_937_);
if (v___x_939_ == 0)
{
lean_dec_ref(v___x_933_);
lean_dec_ref(v___x_929_);
return l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_917_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
}
else
{
lean_object* v_arg_942_; lean_object* v_arg_943_; lean_object* v___y_944_; uint8_t v___y_945_; 
v_arg_942_ = lean_ctor_get(v___x_929_, 1);
lean_inc_ref(v_arg_942_);
lean_dec_ref(v___x_929_);
v_arg_943_ = lean_ctor_get(v___x_933_, 1);
lean_inc_ref(v_arg_943_);
lean_dec_ref(v___x_933_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v___y_919_, v___y_927_);
v___y_944_ = _res.v0;
v___y_945_ = _res.v1;
}
if (v___y_945_ == 0)
{
lean_object* v_natToIntMap_946_; uint8_t v___x_947_; lean_object* v___y_948_; uint8_t v___y_949_; 
v_natToIntMap_946_ = lean_ctor_get(v___y_944_, 3);
lean_inc_ref(v_natToIntMap_946_);
lean_dec(v___y_944_);
v___x_947_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_natToIntMap_946_, v___y_917_);
lean_dec_ref(v_natToIntMap_946_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v___y_917_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
if (v___x_947_ == 0)
{
lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___y_953_; uint8_t v___y_954_; 
v___x_950_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___closed__5);
v___x_951_ = l_Lean_mkAppB(v___x_950_, v_arg_943_, v_arg_942_);
v___x_952_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushNewFact(v___x_951_, v___x_952_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_953_ = _res.v0;
v___y_954_ = _res.v1;
}
if (v___y_954_ == 0)
{
uint8_t v_tag_955_; 
lean_dec(v___y_953_);
v_tag_955_ = 0;
struct lean_results_1 _res = {v___y_948_, v_tag_955_};
return _res;
}
else
{
uint8_t v_tag_956_; 
lean_dec(v___y_948_);
v_tag_956_ = 1;
struct lean_results_1 _res = {v___y_953_, v_tag_956_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_943_);
lean_dec_ref(v_arg_942_);
struct lean_results_1 _res = {v___y_948_, v___y_949_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_943_);
lean_dec_ref(v_arg_942_);
struct lean_results_1 _res = {v___y_948_, v___y_949_};
return _res;
}
}
else
{
uint8_t v_tag_957_; 
lean_dec_ref(v_arg_943_);
lean_dec_ref(v_arg_942_);
lean_dec_ref(v___y_917_);
v_tag_957_ = 1;
struct lean_results_1 _res = {v___y_944_, v_tag_957_};
return _res;
}
}
}
}
}
v___jp_958_:
{
uint8_t v___x_970_; 
v___x_970_ = l_Lean_Expr_hasExprMVar(v_e_959_);
if (v___x_970_ == 0)
{
lean_inc_ref(v_e_959_);
v___y_917_ = v_e_959_;
v_t_918_ = v_e_959_;
v___y_919_ = v___y_960_;
v___y_920_ = v___y_961_;
v___y_921_ = v___y_962_;
v___y_922_ = v___y_963_;
v___y_923_ = v___y_964_;
v___y_924_ = v___y_965_;
v___y_925_ = v___y_966_;
v___y_926_ = v___y_967_;
v___y_927_ = v___y_968_;
v___y_928_ = v___y_969_;
goto v___jp_916_;
}
else
{
lean_object* v___y_971_; uint8_t v___y_972_; 
lean_inc_ref(v_e_959_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_959_, v___y_967_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
if (v___y_972_ == 0)
{
v___y_917_ = v_e_959_;
v_t_918_ = v___y_971_;
v___y_919_ = v___y_960_;
v___y_920_ = v___y_961_;
v___y_921_ = v___y_962_;
v___y_922_ = v___y_963_;
v___y_923_ = v___y_964_;
v___y_924_ = v___y_965_;
v___y_925_ = v___y_966_;
v___y_926_ = v___y_967_;
v___y_927_ = v___y_968_;
v___y_928_ = v___y_969_;
goto v___jp_916_;
}
else
{
uint8_t v_tag_973_; 
lean_dec_ref(v_e_959_);
v_tag_973_ = 1;
struct lean_results_1 _res = {v___y_971_, v_tag_973_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1___boxed(lean_object* v_e_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_e_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v_res_1147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1147_, 0, _res.v0);
}
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec(v___y_1136_);
return v_res_1147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToInt(lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v___y_1160_; uint8_t v___y_1161_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1(v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
lean_object* v_fst_1162_; lean_object* v_snd_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1174_; 
v_fst_1162_ = lean_ctor_get(v___y_1160_, 0);
v_snd_1163_ = lean_ctor_get(v___y_1160_, 1);
v_isSharedCheck_1174_ = !lean_is_exclusive(v___y_1160_);
if (v_isSharedCheck_1174_ == 0)
{
v___x_1165_ = v___y_1160_;
v_isShared_1166_ = v_isSharedCheck_1174_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_snd_1163_);
lean_inc(v_fst_1162_);
lean_dec(v___y_1160_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1174_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___y_1167_; uint8_t v___y_1168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_fst_1162_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
if (v___y_1168_ == 0)
{
lean_object* v___x_1170_; 
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 0, v___y_1167_);
v___x_1170_ = v___x_1165_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___y_1167_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_snd_1163_);
v___x_1170_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
uint8_t v_tag_1171_; 
v_tag_1171_ = 0;
struct lean_results_1 _res = {v___x_1170_, v_tag_1171_};
return _res;
}
}
else
{
uint8_t v_tag_1173_; 
lean_del_object(v___x_1165_);
lean_dec(v_snd_1163_);
v_tag_1173_ = 1;
struct lean_results_1 _res = {v___y_1167_, v_tag_1173_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1160_, v___y_1161_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToInt___boxed(lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_){
_start:
{
lean_object* v_res_1187_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToInt(v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_);
v_res_1187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1187_, 0, _res.v0);
}
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
lean_dec(v_a_1181_);
lean_dec_ref(v_a_1180_);
lean_dec(v_a_1179_);
lean_dec_ref(v_a_1178_);
lean_dec(v_a_1177_);
lean_dec(v_a_1176_);
return v_res_1187_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0(lean_object* v_00_u03b2_1188_, lean_object* v_x_1189_, lean_object* v_x_1190_){
_start:
{
uint8_t v___x_1191_; 
v___x_1191_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_x_1189_, v_x_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___boxed(lean_object* v_00_u03b2_1192_, lean_object* v_x_1193_, lean_object* v_x_1194_){
_start:
{
uint8_t v_res_1195_; lean_object* v_r_1196_; 
v_res_1195_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0(v_00_u03b2_1192_, v_x_1193_, v_x_1194_);
lean_dec_ref(v_x_1194_);
lean_dec_ref(v_x_1193_);
v_r_1196_ = lean_box(v_res_1195_);
return v_r_1196_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__1_spec__2(lean_object* v_a_1197_){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = lean_nat_to_int(v_a_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0(lean_object* v_00_u03b2_1199_, lean_object* v_x_1200_, size_t v_x_1201_, lean_object* v_x_1202_){
_start:
{
uint8_t v___x_1203_; 
v___x_1203_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___redArg(v_x_1200_, v_x_1201_, v_x_1202_);
return v___x_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1204_, lean_object* v_x_1205_, lean_object* v_x_1206_, lean_object* v_x_1207_){
_start:
{
size_t v_x_27472__boxed_1208_; uint8_t v_res_1209_; lean_object* v_r_1210_; 
v_x_27472__boxed_1208_ = lean_unbox_usize(v_x_1206_);
lean_dec(v_x_1206_);
v_res_1209_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0(v_00_u03b2_1204_, v_x_1205_, v_x_27472__boxed_1208_, v_x_1207_);
lean_dec_ref(v_x_1207_);
lean_dec_ref(v_x_1205_);
v_r_1210_ = lean_box(v_res_1209_);
return v_r_1210_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1211_, lean_object* v_keys_1212_, lean_object* v_vals_1213_, lean_object* v_heq_1214_, lean_object* v_k_1215_, uint8_t v_miss_1216_, size_t v_i_1217_){
_start:
{
uint8_t v___x_1218_; 
v___x_1218_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___redArg(v_keys_1212_, v_k_1215_, v_miss_1216_, v_i_1217_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1219_, lean_object* v_keys_1220_, lean_object* v_vals_1221_, lean_object* v_heq_1222_, lean_object* v_k_1223_, lean_object* v_miss_1224_, lean_object* v_i_1225_){
_start:
{
uint8_t v_miss_boxed_1226_; size_t v_i_boxed_1227_; uint8_t v_res_1228_; lean_object* v_r_1229_; 
v_miss_boxed_1226_ = lean_unbox(v_miss_1224_);
v_i_boxed_1227_ = lean_unbox_usize(v_i_1225_);
lean_dec(v_i_1225_);
v_res_1228_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0_spec__0_spec__1(v_00_u03b2_1219_, v_keys_1220_, v_vals_1221_, v_heq_1222_, v_k_1223_, v_miss_boxed_1226_, v_i_boxed_1227_);
lean_dec_ref(v_k_1223_);
lean_dec_ref(v_vals_1221_);
lean_dec_ref(v_keys_1220_);
v_r_1229_ = lean_box(v_res_1228_);
return v_r_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(lean_object* v_e_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v_e_1237_; lean_object* v___y_1241_; uint8_t v___y_1242_; 
lean_inc_ref(v_e_1230_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1230_, v___y_1232_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
lean_object* v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = l_Lean_Expr_cleanupAnnotations(v___y_1241_);
lean_dec(v___y_1241_);
v___x_1244_ = l_Lean_Expr_isApp(v___x_1243_);
if (v___x_1244_ == 0)
{
lean_dec_ref(v___x_1243_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1245_; uint8_t v___x_1246_; 
v___x_1245_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1243_);
v___x_1246_ = l_Lean_Expr_isApp(v___x_1245_);
if (v___x_1246_ == 0)
{
lean_dec_ref(v___x_1245_);
lean_dec_ref(v___x_1243_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1245_);
v___x_1248_ = l_Lean_Expr_isApp(v___x_1247_);
if (v___x_1248_ == 0)
{
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___x_1245_);
lean_dec_ref(v___x_1243_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
v___x_1249_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1247_);
v___x_1250_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1251_ = l_Lean_Expr_isConstOf(v___x_1249_, v___x_1250_);
if (v___x_1251_ == 0)
{
uint8_t v___x_1252_; 
v___x_1252_ = l_Lean_Expr_isApp(v___x_1249_);
if (v___x_1252_ == 0)
{
lean_dec_ref(v___x_1249_);
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___x_1245_);
lean_dec_ref(v___x_1243_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1249_);
lean_dec_ref(v___x_1249_);
v___x_1254_ = l_Lean_Expr_isApp(v___x_1253_);
if (v___x_1254_ == 0)
{
lean_dec_ref(v___x_1253_);
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___x_1245_);
lean_dec_ref(v___x_1243_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1255_; uint8_t v___x_1256_; 
v___x_1255_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1253_);
lean_dec_ref(v___x_1253_);
v___x_1256_ = l_Lean_Expr_isApp(v___x_1255_);
if (v___x_1256_ == 0)
{
lean_dec_ref(v___x_1255_);
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___x_1245_);
lean_dec_ref(v___x_1243_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v_arg_1257_; lean_object* v_arg_1258_; lean_object* v_arg_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v_arg_1257_ = lean_ctor_get(v___x_1243_, 1);
lean_inc_ref(v_arg_1257_);
lean_dec_ref(v___x_1243_);
v_arg_1258_ = lean_ctor_get(v___x_1245_, 1);
lean_inc_ref(v_arg_1258_);
lean_dec_ref(v___x_1245_);
v_arg_1259_ = lean_ctor_get(v___x_1247_, 1);
lean_inc_ref(v_arg_1259_);
lean_dec_ref(v___x_1247_);
v___x_1260_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1255_);
lean_dec_ref(v___x_1255_);
v___x_1261_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_1262_ = l_Lean_Expr_isConstOf(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_1264_ = l_Lean_Expr_isConstOf(v___x_1260_, v___x_1263_);
if (v___x_1264_ == 0)
{
lean_object* v___x_1265_; uint8_t v___x_1266_; 
v___x_1265_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_1266_ = l_Lean_Expr_isConstOf(v___x_1260_, v___x_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1268_ = l_Lean_Expr_isConstOf(v___x_1260_, v___x_1267_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1269_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1270_ = l_Lean_Expr_isConstOf(v___x_1260_, v___x_1269_);
lean_dec_ref(v___x_1260_);
if (v___x_1270_ == 0)
{
lean_dec_ref(v_arg_1259_);
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___y_1271_; uint8_t v___y_1272_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_1259_, v___y_1232_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
uint8_t v___x_1273_; 
v___x_1273_ = lean_unbox(v___y_1271_);
lean_dec(v___y_1271_);
if (v___x_1273_ == 0)
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___y_1274_; uint8_t v___y_1275_; 
lean_dec_ref(v_e_1230_);
lean_inc_ref(v_arg_1258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1258_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1274_ = _res.v0;
v___y_1275_ = _res.v1;
}
if (v___y_1275_ == 0)
{
lean_object* v_fst_1276_; lean_object* v_snd_1277_; lean_object* v___y_1278_; uint8_t v___y_1279_; 
v_fst_1276_ = lean_ctor_get(v___y_1274_, 0);
lean_inc(v_fst_1276_);
v_snd_1277_ = lean_ctor_get(v___y_1274_, 1);
lean_inc(v_snd_1277_);
lean_dec(v___y_1274_);
lean_inc_ref(v_arg_1257_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1257_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
if (v___y_1279_ == 0)
{
lean_object* v_fst_1280_; lean_object* v_snd_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1292_; 
v_fst_1280_ = lean_ctor_get(v___y_1278_, 0);
v_snd_1281_ = lean_ctor_get(v___y_1278_, 1);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___y_1278_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1283_ = v___y_1278_;
v_isShared_1284_ = v_isSharedCheck_1292_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_snd_1281_);
lean_inc(v_fst_1280_);
lean_dec(v___y_1278_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1292_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; lean_object* v_h_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
v___x_1285_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__1___closed__2);
lean_inc(v_fst_1280_);
lean_inc(v_fst_1276_);
v_h_1286_ = l_Lean_mkApp6(v___x_1285_, v_arg_1258_, v_arg_1257_, v_fst_1276_, v_fst_1280_, v_snd_1277_, v_snd_1281_);
v___x_1287_ = l_Lean_mkIntAdd(v_fst_1276_, v_fst_1280_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v_h_1286_);
lean_ctor_set(v___x_1283_, 0, v___x_1287_);
v___x_1289_ = v___x_1283_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_h_1286_);
v___x_1289_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
uint8_t v_tag_1290_; 
v_tag_1290_ = 0;
struct lean_results_1 _res = {v___x_1289_, v_tag_1290_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1277_);
lean_dec(v_fst_1276_);
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1278_, v___y_1279_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1274_, v___y_1275_};
return _res;
}
}
}
else
{
uint8_t v_tag_1293_; 
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
lean_dec_ref(v_e_1230_);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1293_};
return _res;
}
}
}
else
{
lean_object* v___y_1294_; uint8_t v___y_1295_; 
lean_dec_ref(v___x_1260_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_arg_1259_, v___y_1232_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
if (v___y_1295_ == 0)
{
uint8_t v___x_1296_; 
v___x_1296_ = lean_unbox(v___y_1294_);
lean_dec(v___y_1294_);
if (v___x_1296_ == 0)
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___y_1297_; uint8_t v___y_1298_; 
lean_dec_ref(v_e_1230_);
lean_inc_ref(v_arg_1258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1258_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
if (v___y_1298_ == 0)
{
lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___y_1301_; uint8_t v___y_1302_; 
v_fst_1299_ = lean_ctor_get(v___y_1297_, 0);
lean_inc(v_fst_1299_);
v_snd_1300_ = lean_ctor_get(v___y_1297_, 1);
lean_inc(v_snd_1300_);
lean_dec(v___y_1297_);
lean_inc_ref(v_arg_1257_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1257_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
if (v___y_1302_ == 0)
{
lean_object* v_fst_1303_; lean_object* v_snd_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1315_; 
v_fst_1303_ = lean_ctor_get(v___y_1301_, 0);
v_snd_1304_ = lean_ctor_get(v___y_1301_, 1);
v_isSharedCheck_1315_ = !lean_is_exclusive(v___y_1301_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1306_ = v___y_1301_;
v_isShared_1307_ = v_isSharedCheck_1315_;
goto v_resetjp_1305_;
}
else
{
lean_inc(v_snd_1304_);
lean_inc(v_fst_1303_);
lean_dec(v___y_1301_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1315_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___x_1308_; lean_object* v_h_1309_; lean_object* v___x_1310_; lean_object* v___x_1312_; 
v___x_1308_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__4___closed__2);
lean_inc(v_fst_1303_);
lean_inc(v_fst_1299_);
v_h_1309_ = l_Lean_mkApp6(v___x_1308_, v_arg_1258_, v_arg_1257_, v_fst_1299_, v_fst_1303_, v_snd_1300_, v_snd_1304_);
v___x_1310_ = l_Lean_mkIntMul(v_fst_1299_, v_fst_1303_);
if (v_isShared_1307_ == 0)
{
lean_ctor_set(v___x_1306_, 1, v_h_1309_);
lean_ctor_set(v___x_1306_, 0, v___x_1310_);
v___x_1312_ = v___x_1306_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___x_1310_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_h_1309_);
v___x_1312_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
uint8_t v_tag_1313_; 
v_tag_1313_ = 0;
struct lean_results_1 _res = {v___x_1312_, v_tag_1313_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1301_, v___y_1302_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1297_, v___y_1298_};
return _res;
}
}
}
else
{
uint8_t v_tag_1316_; 
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
lean_dec_ref(v_e_1230_);
v_tag_1316_ = 1;
struct lean_results_1 _res = {v___y_1294_, v_tag_1316_};
return _res;
}
}
}
else
{
lean_object* v___y_1317_; uint8_t v___y_1318_; 
lean_dec_ref(v___x_1260_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_arg_1259_, v___y_1232_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
if (v___y_1318_ == 0)
{
uint8_t v___x_1319_; 
v___x_1319_ = lean_unbox(v___y_1317_);
lean_dec(v___y_1317_);
if (v___x_1319_ == 0)
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___y_1320_; uint8_t v___y_1321_; 
lean_dec_ref(v_e_1230_);
lean_inc_ref(v_arg_1258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1258_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1320_ = _res.v0;
v___y_1321_ = _res.v1;
}
if (v___y_1321_ == 0)
{
lean_object* v_fst_1322_; lean_object* v_snd_1323_; lean_object* v___y_1324_; uint8_t v___y_1325_; 
v_fst_1322_ = lean_ctor_get(v___y_1320_, 0);
lean_inc(v_fst_1322_);
v_snd_1323_ = lean_ctor_get(v___y_1320_, 1);
lean_inc(v_snd_1323_);
lean_dec(v___y_1320_);
lean_inc_ref(v_arg_1257_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1257_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1324_ = _res.v0;
v___y_1325_ = _res.v1;
}
if (v___y_1325_ == 0)
{
lean_object* v_fst_1326_; lean_object* v_snd_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1338_; 
v_fst_1326_ = lean_ctor_get(v___y_1324_, 0);
v_snd_1327_ = lean_ctor_get(v___y_1324_, 1);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___y_1324_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1329_ = v___y_1324_;
v_isShared_1330_ = v_isSharedCheck_1338_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_snd_1327_);
lean_inc(v_fst_1326_);
lean_dec(v___y_1324_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1338_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; lean_object* v_h_1332_; lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1331_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__6___closed__2);
lean_inc(v_fst_1326_);
lean_inc(v_fst_1322_);
v_h_1332_ = l_Lean_mkApp6(v___x_1331_, v_arg_1258_, v_arg_1257_, v_fst_1322_, v_fst_1326_, v_snd_1323_, v_snd_1327_);
v___x_1333_ = l_Lean_mkIntDiv(v_fst_1322_, v_fst_1326_);
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 1, v_h_1332_);
lean_ctor_set(v___x_1329_, 0, v___x_1333_);
v___x_1335_ = v___x_1329_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1333_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v_h_1332_);
v___x_1335_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
uint8_t v_tag_1336_; 
v_tag_1336_ = 0;
struct lean_results_1 _res = {v___x_1335_, v_tag_1336_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1323_);
lean_dec(v_fst_1322_);
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1324_, v___y_1325_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1320_, v___y_1321_};
return _res;
}
}
}
else
{
uint8_t v_tag_1339_; 
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
lean_dec_ref(v_e_1230_);
v_tag_1339_ = 1;
struct lean_results_1 _res = {v___y_1317_, v_tag_1339_};
return _res;
}
}
}
else
{
lean_object* v___y_1340_; uint8_t v___y_1341_; 
lean_dec_ref(v___x_1260_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModNat___redArg(v_arg_1259_, v___y_1232_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
if (v___y_1341_ == 0)
{
uint8_t v___x_1342_; 
v___x_1342_ = lean_unbox(v___y_1340_);
lean_dec(v___y_1340_);
if (v___x_1342_ == 0)
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___y_1343_; uint8_t v___y_1344_; 
lean_dec_ref(v_e_1230_);
lean_inc_ref(v_arg_1258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1258_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1343_ = _res.v0;
v___y_1344_ = _res.v1;
}
if (v___y_1344_ == 0)
{
lean_object* v_fst_1345_; lean_object* v_snd_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; 
v_fst_1345_ = lean_ctor_get(v___y_1343_, 0);
lean_inc(v_fst_1345_);
v_snd_1346_ = lean_ctor_get(v___y_1343_, 1);
lean_inc(v_snd_1346_);
lean_dec(v___y_1343_);
lean_inc_ref(v_arg_1257_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1257_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
lean_object* v_fst_1349_; lean_object* v_snd_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1361_; 
v_fst_1349_ = lean_ctor_get(v___y_1347_, 0);
v_snd_1350_ = lean_ctor_get(v___y_1347_, 1);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___y_1347_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1352_ = v___y_1347_;
v_isShared_1353_ = v_isSharedCheck_1361_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_snd_1350_);
lean_inc(v_fst_1349_);
lean_dec(v___y_1347_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1361_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1354_; lean_object* v_h_1355_; lean_object* v___x_1356_; lean_object* v___x_1358_; 
v___x_1354_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__11___closed__2);
lean_inc(v_fst_1349_);
lean_inc(v_fst_1345_);
v_h_1355_ = l_Lean_mkApp6(v___x_1354_, v_arg_1258_, v_arg_1257_, v_fst_1345_, v_fst_1349_, v_snd_1346_, v_snd_1350_);
v___x_1356_ = l_Lean_mkIntMod(v_fst_1345_, v_fst_1349_);
if (v_isShared_1353_ == 0)
{
lean_ctor_set(v___x_1352_, 1, v_h_1355_);
lean_ctor_set(v___x_1352_, 0, v___x_1356_);
v___x_1358_ = v___x_1352_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v___x_1356_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v_h_1355_);
v___x_1358_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
uint8_t v_tag_1359_; 
v_tag_1359_ = 0;
struct lean_results_1 _res = {v___x_1358_, v_tag_1359_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1346_);
lean_dec(v_fst_1345_);
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1347_, v___y_1348_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1343_, v___y_1344_};
return _res;
}
}
}
else
{
uint8_t v_tag_1362_; 
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
lean_dec_ref(v_e_1230_);
v_tag_1362_ = 1;
struct lean_results_1 _res = {v___y_1340_, v_tag_1362_};
return _res;
}
}
}
else
{
lean_object* v___y_1363_; uint8_t v___y_1364_; 
lean_dec_ref(v___x_1260_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_arg_1259_, v___y_1232_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
uint8_t v___x_1365_; 
v___x_1365_ = lean_unbox(v___y_1363_);
lean_dec(v___y_1363_);
if (v___x_1365_ == 0)
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
else
{
lean_object* v___y_1366_; uint8_t v___y_1367_; 
lean_dec_ref(v_e_1230_);
lean_inc_ref(v_arg_1258_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_arg_1258_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1366_ = _res.v0;
v___y_1367_ = _res.v1;
}
if (v___y_1367_ == 0)
{
lean_object* v_fst_1368_; lean_object* v_snd_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1380_; 
v_fst_1368_ = lean_ctor_get(v___y_1366_, 0);
v_snd_1369_ = lean_ctor_get(v___y_1366_, 1);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___y_1366_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1371_ = v___y_1366_;
v_isShared_1372_ = v_isSharedCheck_1380_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_snd_1369_);
lean_inc(v_fst_1368_);
lean_dec(v___y_1366_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1380_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1373_; lean_object* v_h_1374_; lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1373_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__13___closed__2);
lean_inc(v_fst_1368_);
lean_inc_ref(v_arg_1257_);
v_h_1374_ = l_Lean_mkApp4(v___x_1373_, v_arg_1258_, v_arg_1257_, v_fst_1368_, v_snd_1369_);
v___x_1375_ = l_Lean_mkIntPowNat(v_fst_1368_, v_arg_1257_);
if (v_isShared_1372_ == 0)
{
lean_ctor_set(v___x_1371_, 1, v_h_1374_);
lean_ctor_set(v___x_1371_, 0, v___x_1375_);
v___x_1377_ = v___x_1371_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_h_1374_);
v___x_1377_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
uint8_t v_tag_1378_; 
v_tag_1378_ = 0;
struct lean_results_1 _res = {v___x_1377_, v_tag_1378_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
struct lean_results_1 _res = {v___y_1366_, v___y_1367_};
return _res;
}
}
}
else
{
uint8_t v_tag_1381_; 
lean_dec_ref(v_arg_1258_);
lean_dec_ref(v_arg_1257_);
lean_dec_ref(v_e_1230_);
v_tag_1381_ = 1;
struct lean_results_1 _res = {v___y_1363_, v_tag_1381_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_1382_; uint8_t v___y_1383_; 
lean_dec_ref(v___x_1249_);
lean_dec_ref(v___x_1247_);
lean_dec_ref(v___x_1245_);
lean_dec_ref(v___x_1243_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_e_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
if (lean_obj_tag(v___y_1382_) == 1)
{
lean_object* v_val_1384_; lean_object* v___x_1385_; lean_object* v_h_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v_tag_1390_; 
v_val_1384_ = lean_ctor_get(v___y_1382_, 0);
lean_inc(v_val_1384_);
lean_dec_ref_known(v___y_1382_, 1);
v___x_1385_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__0___closed__4);
v_h_1386_ = l_Lean_Expr_app___override(v___x_1385_, v_e_1230_);
v___x_1387_ = lean_nat_to_int(v_val_1384_);
v___x_1388_ = l_Lean_mkIntLit(v___x_1387_);
lean_dec(v___x_1387_);
v___x_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1388_);
lean_ctor_set(v___x_1389_, 1, v_h_1386_);
v_tag_1390_ = 0;
struct lean_results_1 _res = {v___x_1389_, v_tag_1390_};
return _res;
}
else
{
lean_dec(v___y_1382_);
v_e_1237_ = v_e_1230_;
goto v___jp_1236_;
}
}
else
{
uint8_t v_tag_1391_; 
lean_dec_ref(v_e_1230_);
v_tag_1391_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1391_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1392_; 
lean_dec_ref(v_e_1230_);
v_tag_1392_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1392_};
return _res;
}
v___jp_1236_:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v_tag_1240_; 
v___x_1238_ = l_Lean_mkIntNatCast(v_e_1237_);
v___x_1239_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natCastRefl(v___x_1238_);
v_tag_1240_ = 0;
struct lean_results_1 _res = {v___x_1239_, v_tag_1240_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0___boxed(lean_object* v_e_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v_res_1399_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_e_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v_res_1399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1399_, 0, _res.v0);
}
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
return v_res_1399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(lean_object* v_e_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_){
_start:
{
lean_object* v___y_1406_; uint8_t v___y_1407_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___at___00Lean_Meta_Grind_Arith_Cutsat_natToIntExpr_spec__0(v_e_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_object* v_fst_1408_; uint8_t v_tag_1409_; 
v_fst_1408_ = lean_ctor_get(v___y_1406_, 0);
lean_inc(v_fst_1408_);
lean_dec(v___y_1406_);
v_tag_1409_ = 0;
struct lean_results_1 _res = {v_fst_1408_, v_tag_1409_};
return _res;
}
else
{
uint8_t v_tag_1410_; 
v_tag_1410_ = 1;
struct lean_results_1 _res = {v___y_1406_, v_tag_1410_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr___boxed(lean_object* v_e_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_res_1417_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_natToIntExpr(v_e_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_);
v_res_1417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1417_, 0, _res.v0);
}
lean_dec(v_a_1415_);
lean_dec_ref(v_a_1414_);
lean_dec(v_a_1413_);
lean_dec_ref(v_a_1412_);
return v_res_1417_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5(void){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = lean_unsigned_to_nat(1u);
v___x_1427_ = lean_nat_to_int(v___x_1426_);
return v___x_1427_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__5);
v___x_1429_ = lean_int_neg(v___x_1428_);
return v___x_1429_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = lean_unsigned_to_nat(0u);
v___x_1431_ = lean_nat_to_int(v___x_1430_);
return v___x_1431_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8(void){
_start:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7);
v___x_1433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(lean_object* v_e_1434_, lean_object* v_x_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_){
_start:
{
lean_object* v___x_1450_; uint8_t v___x_1451_; 
v___x_1450_ = l_Lean_Expr_cleanupAnnotations(v_e_1434_);
v___x_1451_ = l_Lean_Expr_isApp(v___x_1450_);
if (v___x_1451_ == 0)
{
lean_dec_ref(v___x_1450_);
lean_dec(v_x_1435_);
goto v___jp_1447_;
}
else
{
lean_object* v___x_1452_; uint8_t v___x_1453_; 
v___x_1452_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1450_);
v___x_1453_ = l_Lean_Expr_isApp(v___x_1452_);
if (v___x_1453_ == 0)
{
lean_dec_ref(v___x_1452_);
lean_dec_ref(v___x_1450_);
lean_dec(v_x_1435_);
goto v___jp_1447_;
}
else
{
lean_object* v___x_1454_; uint8_t v___x_1455_; 
v___x_1454_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1452_);
v___x_1455_ = l_Lean_Expr_isApp(v___x_1454_);
if (v___x_1455_ == 0)
{
lean_dec_ref(v___x_1454_);
lean_dec_ref(v___x_1452_);
lean_dec_ref(v___x_1450_);
lean_dec(v_x_1435_);
goto v___jp_1447_;
}
else
{
lean_object* v___x_1456_; lean_object* v___x_1457_; uint8_t v___x_1458_; 
v___x_1456_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1454_);
lean_dec_ref(v___x_1454_);
v___x_1457_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_1458_ = l_Lean_Expr_isConstOf(v___x_1456_, v___x_1457_);
lean_dec_ref(v___x_1456_);
if (v___x_1458_ == 0)
{
lean_dec_ref(v___x_1452_);
lean_dec_ref(v___x_1450_);
lean_dec(v_x_1435_);
goto v___jp_1447_;
}
else
{
lean_object* v_arg_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; uint8_t v___x_1462_; 
v_arg_1459_ = lean_ctor_get(v___x_1452_, 1);
lean_inc_ref(v_arg_1459_);
lean_dec_ref(v___x_1452_);
v___x_1460_ = l_Lean_Expr_cleanupAnnotations(v_arg_1459_);
lean_dec_ref(v_arg_1459_);
v___x_1461_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4));
v___x_1462_ = l_Lean_Expr_isConstOf(v___x_1460_, v___x_1461_);
lean_dec_ref(v___x_1460_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1463_; uint8_t v_tag_1464_; 
lean_dec_ref(v___x_1450_);
lean_dec(v_x_1435_);
v___x_1463_ = lean_box(0);
v_tag_1464_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
else
{
lean_object* v_arg_1465_; lean_object* v___x_1466_; uint8_t v___x_1467_; 
v_arg_1465_ = lean_ctor_get(v___x_1450_, 1);
lean_inc_ref(v_arg_1465_);
lean_dec_ref(v___x_1450_);
v___x_1466_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1467_ = l_Lean_Expr_isAppOf(v_arg_1465_, v___x_1466_);
if (v___x_1467_ == 0)
{
lean_object* v___y_1468_; uint8_t v___y_1469_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1436_, v_a_1444_);
v___y_1468_ = _res.v0;
v___y_1469_ = _res.v1;
}
if (v___y_1469_ == 0)
{
lean_object* v_natDef_1470_; uint8_t v___x_1471_; 
v_natDef_1470_ = lean_ctor_get(v___y_1468_, 4);
lean_inc_ref(v_natDef_1470_);
lean_dec(v___y_1468_);
v___x_1471_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_natDef_1470_, v_arg_1465_);
lean_dec_ref(v_natDef_1470_);
if (v___x_1471_ == 0)
{
lean_object* v___y_1472_; uint8_t v___y_1473_; 
lean_inc_ref(v_arg_1465_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNatVar(v_arg_1465_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_);
v___y_1472_ = _res.v0;
v___y_1473_ = _res.v1;
}
if (v___y_1473_ == 0)
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
lean_dec(v___y_1472_);
v___x_1474_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6);
v___x_1475_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8);
v___x_1476_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1474_);
lean_ctor_set(v___x_1476_, 1, v_x_1435_);
lean_ctor_set(v___x_1476_, 2, v___x_1475_);
v___x_1477_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1477_, 0, v_arg_1465_);
v___x_1478_ = lean_box(0);
v___x_1479_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1476_);
lean_ctor_set(v___x_1479_, 1, v___x_1477_);
lean_ctor_set(v___x_1479_, 2, v___x_1478_);
v___x_1480_ = lean_grind_cutsat_assert_le(v___x_1479_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1480_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1480_);
lean_dec_ref(v___x_1480_);
return _res;
}
else
{
uint8_t v_tag_1481_; 
lean_dec_ref(v_arg_1465_);
lean_dec(v_x_1435_);
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1472_, v_tag_1481_};
return _res;
}
}
else
{
lean_object* v___x_1482_; uint8_t v_tag_1483_; 
lean_dec_ref(v_arg_1465_);
lean_dec(v_x_1435_);
v___x_1482_ = lean_box(0);
v_tag_1483_ = 0;
struct lean_results_1 _res = {v___x_1482_, v_tag_1483_};
return _res;
}
}
else
{
uint8_t v_tag_1484_; 
lean_dec_ref(v_arg_1465_);
lean_dec(v_x_1435_);
v_tag_1484_ = 1;
struct lean_results_1 _res = {v___y_1468_, v_tag_1484_};
return _res;
}
}
else
{
lean_object* v___x_1485_; uint8_t v_tag_1486_; 
lean_dec_ref(v_arg_1465_);
lean_dec(v_x_1435_);
v___x_1485_ = lean_box(0);
v_tag_1486_ = 0;
struct lean_results_1 _res = {v___x_1485_, v_tag_1486_};
return _res;
}
}
}
}
}
}
v___jp_1447_:
{
lean_object* v___x_1448_; uint8_t v_tag_1449_; 
v___x_1448_ = lean_box(0);
v_tag_1449_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1449_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___boxed(lean_object* v_e_1487_, lean_object* v_x_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
lean_object* v_res_1500_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast(v_e_1487_, v_x_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v_a_1498_);
lean_dec_ref(v_a_1497_);
lean_dec(v_a_1496_);
lean_dec_ref(v_a_1495_);
lean_dec(v_a_1494_);
lean_dec_ref(v_a_1493_);
lean_dec(v_a_1492_);
lean_dec_ref(v_a_1491_);
lean_dec(v_a_1490_);
lean_dec(v_a_1489_);
lean_dec_ref(v_e_1487_);
return v_res_1500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(lean_object* v_e_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_){
_start:
{
lean_object* v___y_1505_; uint8_t v___y_1506_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1502_, v_a_1503_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
if (v___y_1506_ == 0)
{
lean_object* v_natToIntMap_1507_; uint8_t v___x_1508_; uint8_t v_tag_1509_; lean_object* v___x_1510_; 
v_natToIntMap_1507_ = lean_ctor_get(v___y_1505_, 3);
lean_inc_ref(v_natToIntMap_1507_);
lean_dec(v___y_1505_);
v___x_1508_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_natToInt_spec__0___redArg(v_natToIntMap_1507_, v_e_1501_);
lean_dec_ref(v_natToIntMap_1507_);
v_tag_1509_ = 0;
v___x_1510_ = lean_box(v___x_1508_);
struct lean_results_1 _res = {v___x_1510_, v_tag_1509_};
return _res;
}
else
{
uint8_t v_tag_1511_; 
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___y_1505_, v_tag_1511_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg___boxed(lean_object* v_e_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_){
_start:
{
lean_object* v_res_1516_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(v_e_1512_, v_a_1513_, v_a_1514_);
v_res_1516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1516_, 0, _res.v0);
}
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec_ref(v_e_1512_);
return v_res_1516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm(lean_object* v_e_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___redArg(v_e_1517_, v_a_1518_, v_a_1526_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm___boxed(lean_object* v_e_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_){
_start:
{
lean_object* v_res_1543_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isNatTerm(v_e_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_);
v_res_1543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1543_, 0, _res.v0);
}
lean_dec(v_a_1541_);
lean_dec_ref(v_a_1540_);
lean_dec(v_a_1539_);
lean_dec_ref(v_a_1538_);
lean_dec(v_a_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
lean_dec(v_a_1533_);
lean_dec(v_a_1532_);
lean_dec_ref(v_e_1531_);
return v_res_1543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(lean_object* v_e_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v___y_1555_; lean_object* v___y_1574_; uint8_t v___y_1575_; 
lean_inc_ref(v_e_1544_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1544_, v_a_1546_);
v___y_1574_ = _res.v0;
v___y_1575_ = _res.v1;
}
if (v___y_1575_ == 0)
{
lean_object* v___x_1576_; uint8_t v___x_1577_; 
v___x_1576_ = l_Lean_Expr_cleanupAnnotations(v___y_1574_);
lean_dec(v___y_1574_);
v___x_1577_ = l_Lean_Expr_isApp(v___x_1576_);
if (v___x_1577_ == 0)
{
lean_dec_ref(v___x_1576_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1576_);
v___x_1579_ = l_Lean_Expr_isApp(v___x_1578_);
if (v___x_1579_ == 0)
{
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1576_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1580_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1578_);
v___x_1581_ = l_Lean_Expr_isApp(v___x_1580_);
if (v___x_1581_ == 0)
{
lean_dec_ref(v___x_1580_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1576_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1582_; lean_object* v___x_1583_; uint8_t v___x_1584_; 
v___x_1582_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1580_);
v___x_1583_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1584_ = l_Lean_Expr_isConstOf(v___x_1582_, v___x_1583_);
if (v___x_1584_ == 0)
{
uint8_t v___x_1585_; 
v___x_1585_ = l_Lean_Expr_isApp(v___x_1582_);
if (v___x_1585_ == 0)
{
lean_dec_ref(v___x_1582_);
lean_dec_ref(v___x_1580_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1576_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1586_; uint8_t v___x_1587_; 
v___x_1586_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1582_);
lean_dec_ref(v___x_1582_);
v___x_1587_ = l_Lean_Expr_isApp(v___x_1586_);
if (v___x_1587_ == 0)
{
lean_dec_ref(v___x_1586_);
lean_dec_ref(v___x_1580_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1576_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1586_);
lean_dec_ref(v___x_1586_);
v___x_1589_ = l_Lean_Expr_isApp(v___x_1588_);
if (v___x_1589_ == 0)
{
lean_dec_ref(v___x_1588_);
lean_dec_ref(v___x_1580_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1576_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v_arg_1590_; lean_object* v_arg_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v_arg_1590_ = lean_ctor_get(v___x_1578_, 1);
lean_inc_ref(v_arg_1590_);
lean_dec_ref(v___x_1578_);
v_arg_1591_ = lean_ctor_get(v___x_1580_, 1);
lean_inc_ref(v_arg_1591_);
lean_dec_ref(v___x_1580_);
v___x_1592_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1588_);
lean_dec_ref(v___x_1588_);
v___x_1593_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_1594_ = l_Lean_Expr_isConstOf(v___x_1592_, v___x_1593_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1595_; uint8_t v___x_1596_; 
v___x_1595_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_1596_ = l_Lean_Expr_isConstOf(v___x_1592_, v___x_1595_);
if (v___x_1596_ == 0)
{
lean_object* v_arg_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; 
v_arg_1597_ = lean_ctor_get(v___x_1576_, 1);
lean_inc_ref(v_arg_1597_);
lean_dec_ref(v___x_1576_);
v___x_1598_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_1599_ = l_Lean_Expr_isConstOf(v___x_1592_, v___x_1598_);
if (v___x_1599_ == 0)
{
lean_object* v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1601_ = l_Lean_Expr_isConstOf(v___x_1592_, v___x_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; uint8_t v___x_1603_; 
v___x_1602_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1603_ = l_Lean_Expr_isConstOf(v___x_1592_, v___x_1602_);
lean_dec_ref(v___x_1592_);
if (v___x_1603_ == 0)
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1591_);
lean_dec_ref(v_arg_1590_);
v___y_1555_ = v_a_1546_;
goto v___jp_1554_;
}
else
{
lean_object* v___y_1604_; uint8_t v___y_1605_; 
lean_dec_ref(v_e_1544_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_arg_1591_, v_a_1546_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
uint8_t v___x_1606_; 
v___x_1606_ = lean_unbox(v___y_1604_);
if (v___x_1606_ == 0)
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1604_, v___y_1605_};
return _res;
}
else
{
lean_object* v___y_1607_; uint8_t v___y_1608_; 
lean_dec(v___y_1604_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_arg_1590_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
if (v___y_1608_ == 0)
{
uint8_t v___x_1609_; 
v___x_1609_ = lean_unbox(v___y_1607_);
if (v___x_1609_ == 0)
{
lean_dec_ref(v_arg_1597_);
struct lean_results_1 _res = {v___y_1607_, v___y_1608_};
return _res;
}
else
{
lean_dec(v___y_1607_);
v_e_1544_ = v_arg_1597_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1597_);
struct lean_results_1 _res = {v___y_1607_, v___y_1608_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1604_, v___y_1605_};
return _res;
}
}
}
else
{
lean_object* v___y_1612_; uint8_t v___y_1613_; 
lean_dec_ref(v___x_1592_);
lean_dec_ref(v_e_1544_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_arg_1591_, v_a_1546_);
v___y_1612_ = _res.v0;
v___y_1613_ = _res.v1;
}
if (v___y_1613_ == 0)
{
uint8_t v___x_1614_; 
v___x_1614_ = lean_unbox(v___y_1612_);
if (v___x_1614_ == 0)
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1612_, v___y_1613_};
return _res;
}
else
{
lean_object* v___y_1615_; uint8_t v___y_1616_; 
lean_dec(v___y_1612_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_arg_1590_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v___y_1615_ = _res.v0;
v___y_1616_ = _res.v1;
}
if (v___y_1616_ == 0)
{
uint8_t v___x_1617_; 
v___x_1617_ = lean_unbox(v___y_1615_);
if (v___x_1617_ == 0)
{
lean_dec_ref(v_arg_1597_);
struct lean_results_1 _res = {v___y_1615_, v___y_1616_};
return _res;
}
else
{
lean_dec(v___y_1615_);
v_e_1544_ = v_arg_1597_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1597_);
struct lean_results_1 _res = {v___y_1615_, v___y_1616_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1612_, v___y_1613_};
return _res;
}
}
}
else
{
lean_object* v___y_1620_; uint8_t v___y_1621_; 
lean_dec_ref(v___x_1592_);
lean_dec_ref(v_e_1544_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivInt___redArg(v_arg_1591_, v_a_1546_);
v___y_1620_ = _res.v0;
v___y_1621_ = _res.v1;
}
if (v___y_1621_ == 0)
{
uint8_t v___x_1622_; 
v___x_1622_ = lean_unbox(v___y_1620_);
if (v___x_1622_ == 0)
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1620_, v___y_1621_};
return _res;
}
else
{
lean_object* v___y_1623_; uint8_t v___y_1624_; 
lean_dec(v___y_1620_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_arg_1590_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v___y_1623_ = _res.v0;
v___y_1624_ = _res.v1;
}
if (v___y_1624_ == 0)
{
uint8_t v___x_1625_; 
v___x_1625_ = lean_unbox(v___y_1623_);
if (v___x_1625_ == 0)
{
lean_dec_ref(v_arg_1597_);
struct lean_results_1 _res = {v___y_1623_, v___y_1624_};
return _res;
}
else
{
lean_dec(v___y_1623_);
v_e_1544_ = v_arg_1597_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1597_);
struct lean_results_1 _res = {v___y_1623_, v___y_1624_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1597_);
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1620_, v___y_1621_};
return _res;
}
}
}
else
{
lean_object* v___y_1628_; uint8_t v___y_1629_; 
lean_dec_ref(v___x_1592_);
lean_dec_ref(v___x_1576_);
lean_dec_ref(v_e_1544_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModInt___redArg(v_arg_1591_, v_a_1546_);
v___y_1628_ = _res.v0;
v___y_1629_ = _res.v1;
}
if (v___y_1629_ == 0)
{
uint8_t v___x_1630_; 
v___x_1630_ = lean_unbox(v___y_1628_);
if (v___x_1630_ == 0)
{
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1628_, v___y_1629_};
return _res;
}
else
{
lean_dec(v___y_1628_);
v_e_1544_ = v_arg_1590_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1628_, v___y_1629_};
return _res;
}
}
}
else
{
lean_object* v___y_1633_; uint8_t v___y_1634_; 
lean_dec_ref(v___x_1592_);
lean_dec_ref(v___x_1576_);
lean_dec_ref(v_e_1544_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowInt___redArg(v_arg_1591_, v_a_1546_);
v___y_1633_ = _res.v0;
v___y_1634_ = _res.v1;
}
if (v___y_1634_ == 0)
{
uint8_t v___x_1635_; 
v___x_1635_ = lean_unbox(v___y_1633_);
if (v___x_1635_ == 0)
{
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1633_, v___y_1634_};
return _res;
}
else
{
lean_dec(v___y_1633_);
v_e_1544_ = v_arg_1590_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_1590_);
struct lean_results_1 _res = {v___y_1633_, v___y_1634_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_1638_; uint8_t v___y_1639_; 
lean_dec_ref(v___x_1582_);
lean_dec_ref(v___x_1580_);
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1576_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_e_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v___y_1638_ = _res.v0;
v___y_1639_ = _res.v1;
}
if (v___y_1639_ == 0)
{
if (lean_obj_tag(v___y_1638_) == 1)
{
lean_object* v_val_1640_; lean_object* v___x_1641_; uint8_t v___x_1642_; uint8_t v_tag_1643_; lean_object* v___x_1644_; 
v_val_1640_ = lean_ctor_get(v___y_1638_, 0);
lean_inc(v_val_1640_);
lean_dec_ref_known(v___y_1638_, 1);
v___x_1641_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__7);
v___x_1642_ = lean_int_dec_le(v___x_1641_, v_val_1640_);
lean_dec(v_val_1640_);
v_tag_1643_ = 0;
v___x_1644_ = lean_box(v___x_1642_);
struct lean_results_1 _res = {v___x_1644_, v_tag_1643_};
return _res;
}
else
{
uint8_t v___x_1645_; uint8_t v_tag_1646_; lean_object* v___x_1647_; 
lean_dec(v___y_1638_);
v___x_1645_ = 0;
v_tag_1646_ = 0;
v___x_1647_ = lean_box(v___x_1645_);
struct lean_results_1 _res = {v___x_1647_, v_tag_1646_};
return _res;
}
}
else
{
uint8_t v_tag_1648_; 
v_tag_1648_ = 1;
struct lean_results_1 _res = {v___y_1638_, v_tag_1648_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1649_; 
lean_dec_ref(v_e_1544_);
v_tag_1649_ = 1;
struct lean_results_1 _res = {v___y_1574_, v_tag_1649_};
return _res;
}
v___jp_1550_:
{
uint8_t v___x_1551_; uint8_t v_tag_1552_; lean_object* v___x_1553_; 
v___x_1551_ = 0;
v_tag_1552_ = 0;
v___x_1553_ = lean_box(v___x_1551_);
struct lean_results_1 _res = {v___x_1553_, v_tag_1552_};
return _res;
}
v___jp_1554_:
{
lean_object* v___y_1556_; uint8_t v___y_1557_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1544_, v___y_1555_);
v___y_1556_ = _res.v0;
v___y_1557_ = _res.v1;
}
if (v___y_1557_ == 0)
{
lean_object* v___x_1558_; uint8_t v___x_1559_; 
v___x_1558_ = l_Lean_Expr_cleanupAnnotations(v___y_1556_);
lean_dec(v___y_1556_);
v___x_1559_ = l_Lean_Expr_isApp(v___x_1558_);
if (v___x_1559_ == 0)
{
lean_dec_ref(v___x_1558_);
goto v___jp_1550_;
}
else
{
lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1560_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1558_);
lean_dec_ref(v___x_1558_);
v___x_1561_ = l_Lean_Expr_isApp(v___x_1560_);
if (v___x_1561_ == 0)
{
lean_dec_ref(v___x_1560_);
goto v___jp_1550_;
}
else
{
lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1562_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1560_);
v___x_1563_ = l_Lean_Expr_isApp(v___x_1562_);
if (v___x_1563_ == 0)
{
lean_dec_ref(v___x_1562_);
lean_dec_ref(v___x_1560_);
goto v___jp_1550_;
}
else
{
lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; 
v___x_1564_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1562_);
lean_dec_ref(v___x_1562_);
v___x_1565_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_1566_ = l_Lean_Expr_isConstOf(v___x_1564_, v___x_1565_);
lean_dec_ref(v___x_1564_);
if (v___x_1566_ == 0)
{
lean_dec_ref(v___x_1560_);
goto v___jp_1550_;
}
else
{
lean_object* v_arg_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; uint8_t v___x_1570_; uint8_t v_tag_1571_; lean_object* v___x_1572_; 
v_arg_1567_ = lean_ctor_get(v___x_1560_, 1);
lean_inc_ref(v_arg_1567_);
lean_dec_ref(v___x_1560_);
v___x_1568_ = l_Lean_Expr_cleanupAnnotations(v_arg_1567_);
lean_dec_ref(v_arg_1567_);
v___x_1569_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__4));
v___x_1570_ = l_Lean_Expr_isConstOf(v___x_1568_, v___x_1569_);
lean_dec_ref(v___x_1568_);
v_tag_1571_ = 0;
v___x_1572_ = lean_box(v___x_1570_);
struct lean_results_1 _res = {v___x_1572_, v_tag_1571_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1573_; 
v_tag_1573_ = 1;
struct lean_results_1 _res = {v___y_1556_, v_tag_1573_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg___boxed(lean_object* v_e_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v_res_1656_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_e_1650_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
v_res_1656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1656_, 0, _res.v0);
}
lean_dec(v_a_1654_);
lean_dec_ref(v_a_1653_);
lean_dec(v_a_1652_);
lean_dec_ref(v_a_1651_);
return v_res_1656_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(lean_object* v_msg_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v___f_1664_; lean_object* v___x_1711__overap_1665_; lean_object* v___x_1666_; 
v___f_1664_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___closed__0));
v___x_1711__overap_1665_ = lean_panic_fn_borrowed(v___f_1664_, v_msg_1658_);
lean_inc(v___y_1662_);
lean_inc_ref(v___y_1661_);
lean_inc(v___y_1660_);
lean_inc_ref(v___y_1659_);
v___x_1666_ = lean_apply_5(v___x_1711__overap_1665_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1666_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1666_);
lean_dec_ref(v___x_1666_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0___boxed(lean_object* v_msg_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
lean_object* v_res_1673_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(v_msg_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_);
v_res_1673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1673_, 0, _res.v0);
}
lean_dec(v___y_1671_);
lean_dec_ref(v___y_1670_);
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
return v_res_1673_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3(void){
_start:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1677_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__2));
v___x_1678_ = lean_unsigned_to_nat(43u);
v___x_1679_ = lean_unsigned_to_nat(169u);
v___x_1680_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__1));
v___x_1681_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__0));
v___x_1682_ = l_mkPanicMessageWithDecl(v___x_1681_, v___x_1680_, v___x_1679_, v___x_1678_, v___x_1677_);
return v___x_1682_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7(void){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1689_ = lean_box(0);
v___x_1690_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__6));
v___x_1691_ = l_Lean_mkConst(v___x_1690_, v___x_1689_);
return v___x_1691_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10(void){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1697_ = lean_box(0);
v___x_1698_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__9));
v___x_1699_ = l_Lean_mkConst(v___x_1698_, v___x_1697_);
return v___x_1699_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13(void){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1705_ = lean_box(0);
v___x_1706_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__12));
v___x_1707_ = l_Lean_mkConst(v___x_1706_, v___x_1705_);
return v___x_1707_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16(void){
_start:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1713_ = lean_box(0);
v___x_1714_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__15));
v___x_1715_ = l_Lean_mkConst(v___x_1714_, v___x_1713_);
return v___x_1715_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19(void){
_start:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1721_ = lean_box(0);
v___x_1722_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__18));
v___x_1723_ = l_Lean_mkConst(v___x_1722_, v___x_1721_);
return v___x_1723_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22(void){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1729_ = lean_box(0);
v___x_1730_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__21));
v___x_1731_ = l_Lean_mkConst(v___x_1730_, v___x_1729_);
return v___x_1731_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1737_ = lean_box(0);
v___x_1738_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__24));
v___x_1739_ = l_Lean_mkConst(v___x_1738_, v___x_1737_);
return v___x_1739_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(lean_object* v_e_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1774_; uint8_t v___y_1775_; 
lean_inc_ref(v_e_1740_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1740_, v_a_1742_);
v___y_1774_ = _res.v0;
v___y_1775_ = _res.v1;
}
if (v___y_1775_ == 0)
{
lean_object* v___x_1776_; uint8_t v___x_1777_; 
v___x_1776_ = l_Lean_Expr_cleanupAnnotations(v___y_1774_);
lean_dec(v___y_1774_);
v___x_1777_ = l_Lean_Expr_isApp(v___x_1776_);
if (v___x_1777_ == 0)
{
lean_dec_ref(v___x_1776_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1776_);
v___x_1779_ = l_Lean_Expr_isApp(v___x_1778_);
if (v___x_1779_ == 0)
{
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1778_);
v___x_1781_ = l_Lean_Expr_isApp(v___x_1780_);
if (v___x_1781_ == 0)
{
lean_dec_ref(v___x_1780_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; 
v___x_1782_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1780_);
lean_dec_ref(v___x_1780_);
v___x_1783_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1784_ = l_Lean_Expr_isConstOf(v___x_1782_, v___x_1783_);
if (v___x_1784_ == 0)
{
uint8_t v___x_1785_; 
v___x_1785_ = l_Lean_Expr_isApp(v___x_1782_);
if (v___x_1785_ == 0)
{
lean_dec_ref(v___x_1782_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1782_);
lean_dec_ref(v___x_1782_);
v___x_1787_ = l_Lean_Expr_isApp(v___x_1786_);
if (v___x_1787_ == 0)
{
lean_dec_ref(v___x_1786_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v___x_1788_; uint8_t v___x_1789_; 
v___x_1788_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1786_);
lean_dec_ref(v___x_1786_);
v___x_1789_ = l_Lean_Expr_isApp(v___x_1788_);
if (v___x_1789_ == 0)
{
lean_dec_ref(v___x_1788_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v_arg_1790_; lean_object* v_arg_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; uint8_t v___x_1794_; 
v_arg_1790_ = lean_ctor_get(v___x_1776_, 1);
lean_inc_ref(v_arg_1790_);
lean_dec_ref(v___x_1776_);
v_arg_1791_ = lean_ctor_get(v___x_1778_, 1);
lean_inc_ref(v_arg_1791_);
lean_dec_ref(v___x_1778_);
v___x_1792_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1788_);
lean_dec_ref(v___x_1788_);
v___x_1793_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__5));
v___x_1794_ = l_Lean_Expr_isConstOf(v___x_1792_, v___x_1793_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; uint8_t v___x_1796_; 
v___x_1795_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__8));
v___x_1796_ = l_Lean_Expr_isConstOf(v___x_1792_, v___x_1795_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; uint8_t v___x_1798_; 
v___x_1797_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__11));
v___x_1798_ = l_Lean_Expr_isConstOf(v___x_1792_, v___x_1797_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1799_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__14));
v___x_1800_ = l_Lean_Expr_isConstOf(v___x_1792_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; uint8_t v___x_1802_; 
v___x_1801_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__17));
v___x_1802_ = l_Lean_Expr_isConstOf(v___x_1792_, v___x_1801_);
lean_dec_ref(v___x_1792_);
if (v___x_1802_ == 0)
{
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
v___y_1755_ = v_a_1741_;
v___y_1756_ = v_a_1742_;
v___y_1757_ = v_a_1743_;
v___y_1758_ = v_a_1744_;
goto v___jp_1754_;
}
else
{
lean_object* v___y_1803_; uint8_t v___y_1804_; 
lean_dec_ref(v_e_1740_);
lean_inc_ref(v_arg_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1791_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
if (v___y_1804_ == 0)
{
lean_object* v___y_1805_; uint8_t v___y_1806_; 
lean_inc_ref(v_arg_1790_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1790_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1805_ = _res.v0;
v___y_1806_ = _res.v1;
}
if (v___y_1806_ == 0)
{
lean_object* v___x_1807_; lean_object* v___x_1808_; uint8_t v_tag_1809_; 
v___x_1807_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__10);
v___x_1808_ = l_Lean_mkApp4(v___x_1807_, v_arg_1791_, v_arg_1790_, v___y_1803_, v___y_1805_);
v_tag_1809_ = 0;
struct lean_results_1 _res = {v___x_1808_, v_tag_1809_};
return _res;
}
else
{
lean_dec(v___y_1803_);
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1805_, v___y_1806_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1803_, v___y_1804_};
return _res;
}
}
}
else
{
lean_object* v___y_1810_; uint8_t v___y_1811_; 
lean_dec_ref(v___x_1792_);
lean_dec_ref(v_e_1740_);
lean_inc_ref(v_arg_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1791_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1810_ = _res.v0;
v___y_1811_ = _res.v1;
}
if (v___y_1811_ == 0)
{
lean_object* v___y_1812_; uint8_t v___y_1813_; 
lean_inc_ref(v_arg_1790_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1790_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
if (v___y_1813_ == 0)
{
lean_object* v___x_1814_; lean_object* v___x_1815_; uint8_t v_tag_1816_; 
v___x_1814_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__13);
v___x_1815_ = l_Lean_mkApp4(v___x_1814_, v_arg_1791_, v_arg_1790_, v___y_1810_, v___y_1812_);
v_tag_1816_ = 0;
struct lean_results_1 _res = {v___x_1815_, v_tag_1816_};
return _res;
}
else
{
lean_dec(v___y_1810_);
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1812_, v___y_1813_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1810_, v___y_1811_};
return _res;
}
}
}
else
{
lean_object* v___y_1817_; uint8_t v___y_1818_; 
lean_dec_ref(v___x_1792_);
lean_dec_ref(v_e_1740_);
lean_inc_ref(v_arg_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1791_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1817_ = _res.v0;
v___y_1818_ = _res.v1;
}
if (v___y_1818_ == 0)
{
lean_object* v___y_1819_; uint8_t v___y_1820_; 
lean_inc_ref(v_arg_1790_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1790_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1819_ = _res.v0;
v___y_1820_ = _res.v1;
}
if (v___y_1820_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v_tag_1823_; 
v___x_1821_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__16);
v___x_1822_ = l_Lean_mkApp4(v___x_1821_, v_arg_1791_, v_arg_1790_, v___y_1817_, v___y_1819_);
v_tag_1823_ = 0;
struct lean_results_1 _res = {v___x_1822_, v_tag_1823_};
return _res;
}
else
{
lean_dec(v___y_1817_);
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1819_, v___y_1820_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1817_, v___y_1818_};
return _res;
}
}
}
else
{
lean_object* v___y_1824_; uint8_t v___y_1825_; 
lean_dec_ref(v___x_1792_);
lean_dec_ref(v_e_1740_);
lean_inc_ref(v_arg_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1791_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1824_ = _res.v0;
v___y_1825_ = _res.v1;
}
if (v___y_1825_ == 0)
{
lean_object* v___x_1826_; lean_object* v___x_1827_; uint8_t v_tag_1828_; 
v___x_1826_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__19);
v___x_1827_ = l_Lean_mkApp3(v___x_1826_, v_arg_1791_, v_arg_1790_, v___y_1824_);
v_tag_1828_ = 0;
struct lean_results_1 _res = {v___x_1827_, v_tag_1828_};
return _res;
}
else
{
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1824_, v___y_1825_};
return _res;
}
}
}
else
{
lean_object* v___y_1829_; uint8_t v___y_1830_; 
lean_dec_ref(v___x_1792_);
lean_dec_ref(v_e_1740_);
lean_inc_ref(v_arg_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_arg_1791_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
if (v___y_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___x_1832_; uint8_t v_tag_1833_; 
v___x_1831_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__22);
v___x_1832_ = l_Lean_mkApp3(v___x_1831_, v_arg_1791_, v_arg_1790_, v___y_1829_);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v___x_1832_, v_tag_1833_};
return _res;
}
else
{
lean_dec_ref(v_arg_1791_);
lean_dec_ref(v_arg_1790_);
struct lean_results_1 _res = {v___y_1829_, v___y_1830_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; uint8_t v_tag_1837_; 
lean_dec_ref(v___x_1782_);
lean_dec_ref(v___x_1778_);
lean_dec_ref(v___x_1776_);
v___x_1834_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__25);
v___x_1835_ = l_Lean_eagerReflBoolTrue;
v___x_1836_ = l_Lean_mkAppB(v___x_1834_, v_e_1740_, v___x_1835_);
v_tag_1837_ = 0;
struct lean_results_1 _res = {v___x_1836_, v_tag_1837_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1740_);
struct lean_results_1 _res = {v___y_1774_, v___y_1775_};
return _res;
}
v___jp_1746_:
{
lean_object* v___x_1751_; 
v___x_1751_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go_spec__0(v___x_1751_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
}
v___jp_1754_:
{
lean_object* v___y_1759_; uint8_t v___y_1760_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1740_, v___y_1756_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
if (v___y_1760_ == 0)
{
lean_object* v___x_1761_; uint8_t v___x_1762_; 
v___x_1761_ = l_Lean_Expr_cleanupAnnotations(v___y_1759_);
lean_dec(v___y_1759_);
v___x_1762_ = l_Lean_Expr_isApp(v___x_1761_);
if (v___x_1762_ == 0)
{
lean_dec_ref(v___x_1761_);
v___y_1747_ = v___y_1755_;
v___y_1748_ = v___y_1756_;
v___y_1749_ = v___y_1757_;
v___y_1750_ = v___y_1758_;
goto v___jp_1746_;
}
else
{
lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1761_);
v___x_1764_ = l_Lean_Expr_isApp(v___x_1763_);
if (v___x_1764_ == 0)
{
lean_dec_ref(v___x_1763_);
lean_dec_ref(v___x_1761_);
v___y_1747_ = v___y_1755_;
v___y_1748_ = v___y_1756_;
v___y_1749_ = v___y_1757_;
v___y_1750_ = v___y_1758_;
goto v___jp_1746_;
}
else
{
lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1763_);
lean_dec_ref(v___x_1763_);
v___x_1766_ = l_Lean_Expr_isApp(v___x_1765_);
if (v___x_1766_ == 0)
{
lean_dec_ref(v___x_1765_);
lean_dec_ref(v___x_1761_);
v___y_1747_ = v___y_1755_;
v___y_1748_ = v___y_1756_;
v___y_1749_ = v___y_1757_;
v___y_1750_ = v___y_1758_;
goto v___jp_1746_;
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; 
v___x_1767_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1765_);
lean_dec_ref(v___x_1765_);
v___x_1768_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_1769_ = l_Lean_Expr_isConstOf(v___x_1767_, v___x_1768_);
lean_dec_ref(v___x_1767_);
if (v___x_1769_ == 0)
{
lean_dec_ref(v___x_1761_);
v___y_1747_ = v___y_1755_;
v___y_1748_ = v___y_1756_;
v___y_1749_ = v___y_1757_;
v___y_1750_ = v___y_1758_;
goto v___jp_1746_;
}
else
{
lean_object* v_arg_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; uint8_t v_tag_1773_; 
v_arg_1770_ = lean_ctor_get(v___x_1761_, 1);
lean_inc_ref(v_arg_1770_);
lean_dec_ref(v___x_1761_);
v___x_1771_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___closed__7);
v___x_1772_ = l_Lean_Expr_app___override(v___x_1771_, v_arg_1770_);
v_tag_1773_ = 0;
struct lean_results_1 _res = {v___x_1772_, v_tag_1773_};
return _res;
}
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_1759_, v___y_1760_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go___boxed(lean_object* v_e_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v_res_1844_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_e_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_);
v_res_1844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1844_, 0, _res.v0);
}
lean_dec(v_a_1842_);
lean_dec_ref(v_a_1841_);
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
return v_res_1844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(lean_object* v_e_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_){
_start:
{
lean_object* v___y_1851_; uint8_t v___y_1852_; 
lean_inc_ref(v_e_1845_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_isNonneg(v_e_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
if (v___y_1852_ == 0)
{
uint8_t v___x_1853_; 
v___x_1853_ = lean_unbox(v___y_1851_);
lean_dec(v___y_1851_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; uint8_t v_tag_1855_; 
lean_dec_ref(v_e_1845_);
v___x_1854_ = lean_box(0);
v_tag_1855_ = 0;
struct lean_results_1 _res = {v___x_1854_, v_tag_1855_};
return _res;
}
else
{
lean_object* v___y_1856_; uint8_t v___y_1857_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f_go(v_e_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_);
v___y_1856_ = _res.v0;
v___y_1857_ = _res.v1;
}
if (v___y_1857_ == 0)
{
lean_object* v___x_1858_; uint8_t v_tag_1859_; 
v___x_1858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1858_, 0, v___y_1856_);
v_tag_1859_ = 0;
struct lean_results_1 _res = {v___x_1858_, v_tag_1859_};
return _res;
}
else
{
uint8_t v_tag_1860_; 
v_tag_1860_ = 1;
struct lean_results_1 _res = {v___y_1856_, v_tag_1860_};
return _res;
}
}
}
else
{
uint8_t v_tag_1861_; 
lean_dec_ref(v_e_1845_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1851_, v_tag_1861_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg___boxed(lean_object* v_e_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_){
_start:
{
lean_object* v_res_1868_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(v_e_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_);
v_res_1868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1868_, 0, _res.v0);
}
lean_dec(v_a_1866_);
lean_dec_ref(v_a_1865_);
lean_dec(v_a_1864_);
lean_dec_ref(v_a_1863_);
return v_res_1868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f(lean_object* v_e_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(v_e_1869_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___boxed(lean_object* v_e_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_){
_start:
{
lean_object* v_res_1895_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f(v_e_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_);
v_res_1895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1895_, 0, _res.v0);
}
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
lean_dec(v_a_1891_);
lean_dec_ref(v_a_1890_);
lean_dec(v_a_1889_);
lean_dec_ref(v_a_1888_);
lean_dec(v_a_1887_);
lean_dec_ref(v_a_1886_);
lean_dec(v_a_1885_);
lean_dec(v_a_1884_);
return v_res_1895_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2(void){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1901_ = lean_box(0);
v___x_1902_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__1));
v___x_1903_ = l_Lean_mkConst(v___x_1902_, v___x_1901_);
return v___x_1903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(lean_object* v_e_1904_, lean_object* v_x_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_){
_start:
{
lean_object* v___x_1917_; uint8_t v___x_1918_; 
v___x_1917_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__2));
v___x_1918_ = l_Lean_Expr_isAppOf(v_e_1904_, v___x_1917_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; uint8_t v___x_1920_; 
v___x_1919_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Nat_0__Lean_Meta_Grind_Arith_Cutsat_natToIntAux___redArg___lam__12___closed__2));
v___x_1920_ = l_Lean_Expr_isAppOf(v_e_1904_, v___x_1919_);
if (v___x_1920_ == 0)
{
lean_object* v___y_1921_; uint8_t v___y_1922_; 
lean_inc_ref(v_e_1904_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkNonnegThm_x3f___redArg(v_e_1904_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
if (v___y_1922_ == 0)
{
if (lean_obj_tag(v___y_1921_) == 1)
{
lean_object* v_val_1923_; lean_object* v___x_1925_; uint8_t v_isShared_1926_; uint8_t v_isSharedCheck_1938_; 
v_val_1923_ = lean_ctor_get(v___y_1921_, 0);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___y_1921_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1925_ = v___y_1921_;
v_isShared_1926_ = v_isSharedCheck_1938_;
goto v_resetjp_1924_;
}
else
{
lean_inc(v_val_1923_);
lean_dec(v___y_1921_);
v___x_1925_ = lean_box(0);
v_isShared_1926_ = v_isSharedCheck_1938_;
goto v_resetjp_1924_;
}
v_resetjp_1924_:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1933_; 
v___x_1927_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___closed__2);
v___x_1928_ = l_Lean_mkAppB(v___x_1927_, v_e_1904_, v_val_1923_);
v___x_1929_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__6);
v___x_1930_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_assertNatCast___closed__8);
v___x_1931_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1929_);
lean_ctor_set(v___x_1931_, 1, v_x_1905_);
lean_ctor_set(v___x_1931_, 2, v___x_1930_);
if (v_isShared_1926_ == 0)
{
lean_ctor_set_tag(v___x_1925_, 6);
lean_ctor_set(v___x_1925_, 0, v___x_1928_);
v___x_1933_ = v___x_1925_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v___x_1928_);
v___x_1933_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = lean_box(0);
v___x_1935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1931_);
lean_ctor_set(v___x_1935_, 1, v___x_1933_);
lean_ctor_set(v___x_1935_, 2, v___x_1934_);
v___x_1936_ = lean_grind_cutsat_assert_le(v___x_1935_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1936_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1936_);
lean_dec_ref(v___x_1936_);
return _res;
}
}
}
else
{
lean_object* v___x_1939_; uint8_t v_tag_1940_; 
lean_dec(v___y_1921_);
lean_dec(v_x_1905_);
lean_dec_ref(v_e_1904_);
v___x_1939_ = lean_box(0);
v_tag_1940_ = 0;
struct lean_results_1 _res = {v___x_1939_, v_tag_1940_};
return _res;
}
}
else
{
uint8_t v_tag_1941_; 
lean_dec(v_x_1905_);
lean_dec_ref(v_e_1904_);
v_tag_1941_ = 1;
struct lean_results_1 _res = {v___y_1921_, v_tag_1941_};
return _res;
}
}
else
{
lean_object* v___x_1942_; uint8_t v_tag_1943_; 
lean_dec(v_x_1905_);
lean_dec_ref(v_e_1904_);
v___x_1942_ = lean_box(0);
v_tag_1943_ = 0;
struct lean_results_1 _res = {v___x_1942_, v_tag_1943_};
return _res;
}
}
else
{
lean_object* v___x_1944_; uint8_t v_tag_1945_; 
lean_dec(v_x_1905_);
lean_dec_ref(v_e_1904_);
v___x_1944_ = lean_box(0);
v_tag_1945_ = 0;
struct lean_results_1 _res = {v___x_1944_, v_tag_1945_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg___boxed(lean_object* v_e_1946_, lean_object* v_x_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_){
_start:
{
lean_object* v_res_1959_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_assertNonneg(v_e_1946_, v_x_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
v_res_1959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1959_, 0, _res.v0);
}
lean_dec(v_a_1957_);
lean_dec_ref(v_a_1956_);
lean_dec(v_a_1955_);
lean_dec_ref(v_a_1954_);
lean_dec(v_a_1953_);
lean_dec_ref(v_a_1952_);
lean_dec(v_a_1951_);
lean_dec_ref(v_a_1950_);
lean_dec(v_a_1949_);
lean_dec(v_a_1948_);
return v_res_1959_;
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
